import Construction
import PowerGap

/-! Qualitative tail interpolation with a prescribed small norm budget.
The scale-change maps act on the unnormalized physical arrays. -/
noncomputable section
open Filter Topology
namespace HorizonTrace

variable {V W : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {t : ℕ → ℝ} {readout : W → ℕ → V} {p : ℕ → W → W → ℝ} {base : W}

def Universal (t : ℕ → ℝ) (readout : W → ℕ → V)
    (p : ℕ → W → W → ℝ) (base : W) : Prop :=
  ∀ x, Widths.Rapid t x → ∀ ε > (0:ℝ), ∀ᶠ N in atTop,
    ∃ w, p 0 w base ≤ ε ∧ ∀ n ≥ N, readout w n = x n

/-- The assumptions ask for control packets and their estimates on a
sufficiently short tail. The constants and exponent may depend on the
width schedule and budget but are uniform in the tail index N. -/
def PacketsOn (s : ℕ → ℝ) (readout : W → ℕ → V)
    (p : ℕ → W → W → ℝ) (base : W) : Prop :=
  ∀ ε > (0:ℝ), ∃ (r K : ℝ) (d : ℕ) (D : ℕ → V → V),
    0 < r ∧ 0 ≤ K ∧ (∀ i, Function.Injective (D i)) ∧
    (∀ i x, ‖D i x‖ ≤ K * ‖x‖ / s i ^ d) ∧
    ∀ᶠ N in atTop, ∃ C F H B,
      Local (fun i => s (i+N)) C r F ∧
      Synthesis (fun i => s (i+N)) r F H
        (fun w i => D (i+N) (readout w (i+N))) p B ∧
      H 0 = base ∧ B 0 * r ≤ ε

theorem of_packets (ht : ∀ i, 0 < t i) (hm : StrictAnti t)
    (hg : PowerGap.Lower t)
    (hp : ∀ (c : ℝ) (d : ℕ), 0 < c → 1 ≤ d →
       (∀ᶠ i in atTop, c*t i^d ≤ t i - t (i+1)) →
       ∃ η : ℝ, 0 < η ∧ PacketsOn (Widths.width t (η*c) d) readout p base) :
    Universal t readout p base := by
  obtain ⟨q,hq,c,hc,N,hN⟩ := hg
  have hgap := eventually_atTop.mpr (show ∃ N, ∀ i ≥ N, c*t i^q ≤ t i - t (i+1) from ⟨N,hN⟩)
  obtain ⟨η,hη,hp'⟩ := hp c q hc hq hgap
  intro x hx ε he
  obtain ⟨r,K,d,D,hr,hk,hi,hd,hl⟩ := hp' ε he
  have h := Widths.every_late_tail ht hm hc hq hgap hη hx hk d
    (y := fun i => D i (x i)) (fun i => hd i _) (half_pos hr)
  filter_upwards [hl,h] with M h₁ h₂
  obtain ⟨C,F,H,B,loc,syn,h0,bb⟩ := h₁
  obtain ⟨_,y,hy,eq,hn⟩ := h₂
  obtain ⟨R,hR⟩ := loc.section_all_orders syn
  obtain ⟨hh,hb,_⟩ := hR y hn.le hy
  rw [h0] at hb
  refine ⟨R y,hb.trans bb,fun n hmn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm]
  exact hi _ ((congrFun hh j).trans (eq j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Necessity only needs a fixed strongest direction in each array and
a common-frame curve which is once continuously differentiable at zero.
The event frame can change with the index. -/
theorem universal_iff (ht : ∀ i, 0 < t i) (hm : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0))
    (hp : ∀ (c : ℝ) (d : ℕ), 0 < c → 1 ≤ d →
       (∀ᶠ i in atTop, c*t i^d ≤ t i - t (i+1)) →
       ∃ η : ℝ, 0 < η ∧ PacketsOn (Widths.width t (η*c) d) readout p base)
    (peak : ℕ → ℝ → V) (hu : ∀ n a, ‖peak n a‖ ≤ |a|)
    (curve : W → ℝ → E) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (reg : ∀ w, p 0 w base ≤ δ → ContDiffAt ℝ 1 (curve w) 0)
    (test : ∀ w, p 0 w base ≤ δ → ∀ n a, readout w n = peak n a →
       c*a ≤ ‖curve w (t n)‖ ∧ (a = 0 → curve w (t n) = 0)) :
    Universal t readout p base ↔ PowerGap.Lower t := by
  refine ⟨fun all => ?_,fun hg => of_packets ht hm hg hp⟩
  by_contra hg
  obtain ⟨f,_,hf,_,hbad⟩ := PowerGap.smooth_exclusion (E := E) ht hm.antitone hz hg
  have hrapid : Widths.Rapid t (fun n => peak n (f n)) := by
    intro d
    obtain ⟨B,hB,hs⟩ := hf d
    exact ⟨B,hB,fun i => (hu i _).trans (hs i)⟩
  obtain ⟨N,w,hw,he⟩ := (all _ hrapid δ hd).exists
  exact hbad (curve w) (reg _ hw) c hc N (fun n hn => test _ hw n _ (he n hn))

#print axioms of_packets
#print axioms universal_iff
end HorizonTrace
