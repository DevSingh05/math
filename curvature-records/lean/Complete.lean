import Traces
import Mathlib.Tactic.Linarith

/-! The contraction extends on the coefficient stream alone.
The map initially has estimates only on finitely supported streams. -/
noncomputable section
open Filter Topology Set Metric
namespace HorizonTrace

variable {V : Type*} [NormedAddCommGroup V] {F : Record V → Record V} {r : ℝ}

structure FiniteData (F : Record V → Record V) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  zero : F 0 = 0
  lip : ∀ x y, Short x → Short y → ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖F x - F y‖ ≤ 1/2 * ‖x-y‖
  triangular : ∀ n x, Short x → ‖x‖ ≤ r → tail n (F x) = tail n (F (tail n x))

namespace FiniteData
variable (H : FiniteData F r)
include H

theorem cauchy {x : Record V} (hx : ‖x‖ ≤ r) :
    CauchySeq (fun n => F (cut n x)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (cut_converges x).cauchySeq ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have hb := H.lip _ _ (cut_short m x) (cut_short n x)
    ((cut_norm _ _).trans hx) ((cut_norm _ _).trans hx)
  rw [dist_eq_norm]
  have hd := hN m hm n hn
  rw [dist_eq_norm] at hd
  exact hb.trans_lt (by linarith)

variable [CompleteSpace V]

theorem extension :
    ∃ G : Record V → Record V, Weyl.Tail.Control tail G r ∧
      ∀ x, ‖x‖ ≤ r → Tendsto (fun n => F (cut n x)) atTop (𝓝 (G x)) := by
  have ex (x : Record V) :
      ∃ u, ‖x‖ ≤ r → Tendsto (fun n => F (cut n x)) atTop (𝓝 u) := by
    by_cases hx : ‖x‖ ≤ r
    · obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (H.cauchy hx)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose G hg using ex
  refine ⟨G,⟨H.nonneg,?_,tail_bound,?_,?_⟩,hg⟩
  · apply tendsto_nhds_unique (hg 0 (by simpa using H.nonneg))
    have hz (n : ℕ) : cut n (0 : Record V) = 0 := by
      apply lp.ext
      funext i
      simp [cut_apply]
    simpa only [hz,H.zero] using
      (show Tendsto (fun n : ℕ => F (cut n 0)) atTop (𝓝 0) by
        simp only [hz,H.zero]
        exact tendsto_const_nhds)
  · intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    apply le_of_tendsto_of_tendsto ((hg x hx).sub (hg y hy)).norm
      (tendsto_const_nhds.mul ((cut_converges x).sub (cut_converges y)).norm)
    exact Eventually.of_forall fun n => H.lip _ _ (cut_short n x) (cut_short n y)
      ((cut_norm _ _).trans hx) ((cut_norm _ _).trans hy)
  · intro n x hx
    rw [mem_closedBall_zero_iff] at hx
    have h1 := ((tail_continuous n).tendsto _).comp (hg x hx)
    have h2 := ((tail_continuous n).tendsto _).comp (hg (tail n x) ((tail_bound n _).trans hx))
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 (Eventually.of_forall fun l => ?_)
    simp only [Function.comp_apply,cut_tail]
    exact H.triangular n _ (cut_short _ _) ((cut_norm _ _).trans hx)

/-- Once the finite bounds are available, the same inverse works on every
rapid tail. Neither the map nor any Cauchy evolution has to be initially
defined by analytic estimates on the nonsmooth completion. -/
theorem sequence_inverse {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (hs : Summable t) :
    ∃ G : Record V → Record V, Weyl.Tail.Control tail G r ∧
      (∀ x, ‖x‖ ≤ r → Tendsto (fun n => F (cut n x)) atTop (𝓝 (G x))) ∧
      ∀ y : Record V, ‖y‖ ≤ r/2 → Flat t y →
        ∃ x : Record V, ‖x‖ ≤ r ∧ Flat t x ∧ x + G x = y ∧
           (∀ n, ‖tail n x‖ ≤ 2 * ‖tail n y‖) ∧
           ∀ d : ℕ, Summable (fun i => ‖x i‖ / t i ^ d) := by
  obtain ⟨G,hg,hlim⟩ := H.extension
  refine ⟨G,hg,hlim,fun y hy hf => ?_⟩
  obtain ⟨x,hx,he,hb,hr⟩ := Weyl.Tail.solve hg hy
  have flat := (flat_iff ht hm hs x).mpr ((hr t).mp ((flat_iff ht hm hs y).mp hf))
  exact ⟨x,mem_closedBall_zero_iff.mp hx,flat,he,hb,flat_summable ht hs flat⟩

/-- A single smooth preimage in a space W of smooth data. The realization
hypothesis only concerns rapid series after multiplication by every
power of reciprocal time. The second clause identifies the response at
the limit of finite controls. -/
theorem one_control {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (hs : Summable t) {W : Type*} (cost : W → ℝ) (readout : W → Record V)
    {B : ℝ} (hb : 0 ≤ B)
    (series : ∀ x : Record V, ‖x‖ ≤ r →
      (∀ d : ℕ, Summable (fun i => ‖x i‖ / t i ^ d)) →
      ∃ w, cost w ≤ B*‖x‖ ∧
        Tendsto (fun n => cut n x + F (cut n x)) atTop (𝓝 (readout w)))
    {y : Record V} (hy : ‖y‖ ≤ r/2) (hf : Flat t y) :
    ∃ w, cost w ≤ B*r ∧ readout w = y := by
  obtain ⟨G,_,lim,hin⟩ := H.sequence_inverse ht hm hs
  obtain ⟨x,hx,_,he,_,hw⟩ := hin y hy hf
  obtain ⟨w,hc,hread⟩ := series x hx hw
  exact ⟨w,hc.trans (mul_le_mul_of_nonneg_left hx hb),
    (tendsto_nhds_unique hread ((cut_converges x).add (lim x hx))).trans he⟩

end FiniteData
#print axioms FiniteData.cauchy
#print axioms FiniteData.extension
#print axioms FiniteData.sequence_inverse
#print axioms FiniteData.one_control
end HorizonTrace
