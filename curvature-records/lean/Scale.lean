import Complete
import Tame
noncomputable section
open Filter Topology Metric Weyl.Weighted
namespace HorizonTrace

variable {V : Type*} [NormedAddCommGroup V]

theorem squares (x : Record V) : Summable (fun i => ‖x i‖^2) := by
  simpa using (lp.memℓp x).summable (by norm_num)

theorem tail_squares (x : Record V) (n : ℕ) :
    remaining (fun i => ‖x i‖^2) n = ‖tail n x‖^2 := by
  rw [sq_norm]
  have h0 : ∑ i ∈ Finset.range n, ‖tail n x i‖^2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [tail_apply, Finset.mem_range.mp hi]
  have hh := (squares (tail n x)).sum_add_tsum_nat_add n
  rw [h0, zero_add] at hh
  rw [← hh]
  unfold remaining
  apply tsum_congr
  intro i
  rw [tail_apply]
  simp

theorem difference (x y : Record V) (n : ℕ) :
    remaining (fun i => ‖(x-y) i‖^2) n = ‖tail n x - tail n y‖^2 := by
  rw [← map_sub,tail_squares]

def weightedSq (w : ℕ → ℝ) (x : Record V) : ℕ → ℝ := fun n => w n * ‖x n‖^2

theorem tails_weighted {r : ℝ} {G : Record V → Record V}
    (hG : Weyl.Tail.Control tail G r) {x y : Record V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    {w : ℕ → ℝ} (hw : Monotone w) (h0 : 0 ≤ w 0)
    (hs : Summable (weightedSq w ((x+G x)-(y+G y)))) :
    Summable (weightedSq w (x-y)) ∧
    (∑' i, weightedSq w (x-y) i) ≤ 4 * ∑' i, weightedSq w ((x+G x)-(y+G y)) i :=
  by
    have h := tame hG (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
      (squares (x-y)) (squares ((x+G x)-(y+G y))) (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _) (difference x y) (difference _ _) hw h0
    exact ⟨h.1.mp hs,h.2.1 hs⟩

variable [CompleteSpace V]

theorem uniform_section {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (hs : Summable t) {r : ℝ} {F : Record V → Record V}
    (H : FiniteData F r) :
    ∃ S : Record V → Record V, ∀ y, ‖y‖ ≤ r/2 →
      ‖S y‖ ≤ r ∧ (Flat t y ↔ Flat t (S y)) ∧
      Tendsto (fun n => cut n (S y) + F (cut n (S y))) atTop (𝓝 y) ∧
      ∀ z, ‖z‖ ≤ r/2 →
        (∀ n, ‖tail n (S y - S z)‖ ≤ 2 * ‖tail n (y-z)‖) ∧
        (∀ w : ℕ → ℝ, Monotone w → 0 ≤ w 0 →
          Summable (weightedSq w (y-z)) →
          Summable (weightedSq w (S y-S z)) ∧
          (∑' i, weightedSq w (S y-S z) i) ≤ 4 * ∑' i, weightedSq w (y-z) i) := by
  obtain ⟨G,hG,hlim⟩ := H.extension
  have inv (y : Record V) : ∃ x, ‖y‖ ≤ r/2 → ‖x‖ ≤ r ∧ x + G x = y := by
    by_cases hy : ‖y‖ ≤ r/2
    · obtain ⟨x,hx,he,_⟩ := Weyl.Tail.solve hG hy
      exact ⟨x,fun _ => ⟨mem_closedBall_zero_iff.mp hx,he⟩⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose S hS using inv
  refine ⟨S,fun y hy => ?_⟩
  obtain ⟨h1,e1⟩ := hS y hy
  refine ⟨h1,?_,?_,?_⟩
  · rw [flat_iff ht hm hs, flat_iff ht hm hs]
    simpa only [e1] using Weyl.Tail.rapid_iff hG t (mem_closedBall_zero_iff.mpr h1)
  · have ha := (cut_converges (S y)).add (hlim (S y) h1)
    rw [e1] at ha
    exact ha
  · intro z hz
    obtain ⟨h2,e2⟩ := hS z hz
    constructor
    · intro n
      rw [map_sub,map_sub]
      simpa only [e1,e2] using (Weyl.Tail.compare hG n
        (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2)).1
    · intro w hw hw0 hsum
      have hh := tails_weighted hG h1 h2 hw hw0
      rw [e1,e2] at hh
      exact hh hsum

#print axioms squares
#print axioms tail_squares
#print axioms difference
#print axioms tails_weighted
#print axioms uniform_section
end HorizonTrace
