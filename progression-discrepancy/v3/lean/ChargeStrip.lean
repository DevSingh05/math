import ChargeTernary
import Chords
import Mathlib.Algebra.Order.Round

/-!
# A common centre for an arbitrary ternary strip

The product contribution is handled one time at a time, so no spectral
positivity hypothesis is needed for this upper bound on the ternary rows.
-/
namespace ChargeTernary
noncomputable section
open ChargeWeights Finset
open Weighted (q3)

def cap (s : ℝ) : ℝ := min (min (Int.fract s) (1-Int.fract s)) c

theorem cap_eq (s : ℝ) : cap s = min |s - (round s : ℤ)| c := by
  rw [abs_sub_round_eq_min]
  rfl

private theorem on_unit (F : ℝ → ℝ) (h : F 0 = F 1)
    (s : ℝ) (z : ℤ) (hz : 0 ≤ s-z ∧ s-z ≤ 1) :
    F (Int.fract s) = F (s-z) := by
  rcases hz.2.eq_or_lt with ht|ht
  · have he : s = ((z+1 : ℤ):ℝ) := by push_cast; linarith
    rw [ht, he, Int.fract_intCast, h]
  have he : ⌊s⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold Int.fract
  rw [he]

private theorem shift (δ s : ℝ) (z : ℤ) (hz : 0 ≤ s-z ∧ s-z ≤ 1) :
    loss δ (Int.fract s) = loss δ (s-z) := by
  apply on_unit _ _ _ _ hz
  simp [loss, min_comm]

private theorem reflect (δ y : ℝ) : loss δ (1-y) = loss δ y := by
  unfold loss
  rw [sub_sub_cancel, min_comm (1-y)]
  ring

private theorem close (δ s : ℝ) (z : ℤ) (hz : |s-z| ≤ 1) :
    loss δ (Int.fract s) = loss δ |s-z| := by
  rcases le_total (z:ℝ) s with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hz ⊢
    exact shift δ s z ⟨sub_nonneg.mpr he, hz⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hz ⊢
    rw [shift δ s (z-1) (by push_cast; constructor <;> linarith)]
    push_cast
    rw [show s-(z-1) = 1-(-(s-z)) by ring, reflect]

theorem common {A h δ γ : ℝ} (d : Data A h δ γ) (u : ℝ) :
    ∃ v : ℝ, ∀ s : ℝ, u ≤ s ∧ s ≤ u+q3 →
      A*(s-v)^2 + γ*(s-u)*(u+q3-s) ≤ A*h^2 + loss δ (Int.fract s) := by
  let z := ⌊u⌋
  have hu : (z:ℝ) ≤ u ∧ u < z+1 := Int.floor_eq_iff.mp rfl
  by_cases ha : u-z ≤ c
  · refine ⟨z+(h+(u-z)/c*(1-2*h)), ?_⟩
    intro s hs
    have ht := inside d ⟨sub_nonneg.mpr hu.1, ha⟩
      (x:=s-u) ⟨by linarith, by linarith⟩
    rw [shift δ s z (by unfold c at ha; constructor <;> linarith)]
    rw [show u-z+(s-u) = s-z by ring] at ht
    linarith only [ht]
  · let k : ℤ := z+1
    have hk : (k:ℝ) = z+1 := by unfold k; push_cast; rfl
    have ha' : 0 ≤ k-u ∧ k-u ≤ q3 := by unfold c at ha; constructor <;> linarith
    refine ⟨k+h*(1-2*(k-u)/q3), ?_⟩
    intro s hs
    have ht := crossing d ha' (x:=s-u) ⟨by linarith, by linarith⟩
    rw [show s-u-(k-u) = s-k by ring] at ht
    have hb : q3 ≤ 1 := by norm_num [q3]
    rw [close δ s k (by rw [abs_le]; constructor <;> linarith)]
    linarith only [ht]

theorem cost {w δ γ : ℝ} (d : valid w δ γ) (u : ℝ) :
    ∃ v : ℝ, ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
      u ≤ x+y+z ∧ x+y+z ≤ u+q3 →
      4/3*((x-v/3)^2+(y-v/3)^2+(z-v/3)^2 + w*(x+y+z-v)^2 +
        γ*(x+y+z-u)*(u+q3-(x+y+z)) - δ*cap (x+y+z)) ≤ ternary w δ := by
  obtain ⟨v,hv⟩ := common d u
  refine ⟨v, ?_⟩
  intro x y z hx hy hz hs
  obtain ⟨i,hi,hi',hl⟩ := Weighted.d3_point hx hy hz
  have he := on_unit (fun s => 2/3*s*(1-s)) (by norm_num) (x+y+z) i ⟨hi,hi'⟩
  have ht := hv _ hs
  unfold loss at ht
  unfold Weighted.d3 at hl
  unfold ternary cap
  linarith only [ht, he, hl]

/-- The coefficients a already include the factor w. -/
theorem products {ι : Type*} {w δ γ : ℝ} (d : valid w δ γ) (u : ℝ) :
    ∃ v : ℝ, ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
      u ≤ x+y+z ∧ x+y+z ≤ u+q3 →
      ∀ (I : Finset ι) (a l r : ι → ℝ), (∀ i ∈ I, 0 ≤ a i) → (∑ i ∈ I, a i = γ) →
      (∀ i ∈ I, u ≤ l i ∧ l i ≤ u+q3) → (∀ i ∈ I, u ≤ r i ∧ r i ≤ u+q3) →
      4/3*((x-v/3)^2+(y-v/3)^2+(z-v/3)^2 + w*(x+y+z-v)^2 +
        (∑ i ∈ I, a i*Chords.gain (l i) (x+y+z) (r i)) - δ*cap (x+y+z)) ≤ ternary w δ := by
  obtain ⟨v,hv⟩ := cost d u
  refine ⟨v, ?_⟩
  intro x y z hx hy hz hs I a l r ha hγ hl hr
  have h : (∑ i ∈ I, a i*Chords.gain (l i) (x+y+z) (r i)) ≤
      γ*((x+y+z-u)*(u+q3-(x+y+z))) := by
    rw [← hγ, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Chords.pointwise (hl i hi) hs (hr i hi)) (ha i hi)
  linarith only [hv x y z hx hy hz hs, h]

end
end ChargeTernary
