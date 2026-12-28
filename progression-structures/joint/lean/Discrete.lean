import Mathlib.Tactic

/-! Eight schedules suffice. Once the coordinate log log log p is fixed,
there is at most one pair consisting of a schedule and an active gap
that can contain that coordinate. -/
namespace EightSchedules
open Finset

def InGap (V w t : ℝ) (j : Fin 8) (h : ℕ) : Prop :=
  let x := V / (96 * 2^h)
  w < x ∧ (32 + (j.val : ℝ))*x ≤ t ∧ t ≤ (32 + (j.val : ℝ))*x + w

private theorem order {V w t : ℝ} (hv : 0 < V) {j k : Fin 8} {h l : ℕ}
    (a : InGap V w t j h) (b : InGap V w t k l) : l ≤ h := by
  by_contra! hlt
  let x := V / (96 * 2^h)
  let y := V / (96 * 2^l)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : y ≤ x/2 := by
    unfold x y
    rw [← div_mul_eq_div_div]
    have hp : (2:ℝ)^(h+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ] at hp
    exact div_le_div_of_nonneg_left hv.le (by positivity)
      (by rw [mul_assoc]; gcongr)
  have hk : (k.val:ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  have h1 : (32 + (j.val:ℝ))*x ≤ t := a.2.1
  have h2 : t ≤ (32 + (k.val:ℝ))*y + w := b.2.2
  have hw : w < x := a.1
  nlinarith [mul_le_mul_of_nonneg_right hk hy.le,
    mul_nonneg (show (0:ℝ) ≤ j.val by positivity) hx.le]

theorem unique {V w t : ℝ} (hv : 0 < V) {j k : Fin 8} {h l : ℕ}
    (a : InGap V w t j h) (b : InGap V w t k l) : j = k ∧ h = l := by
  have he := le_antisymm (order hv b a) (order hv a b)
  subst l
  let x := V / (96 * 2^h)
  have hx : 0 < x := by unfold x; positivity
  have aux {i r : Fin 8} (u : InGap V w t i h) (v : InGap V w t r h) : i ≤ r := by
    by_contra! hlt
    have hlt' : (r.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show r.val+1 ≤ i.val from hlt)
    have hu : (32 + (i.val:ℝ))*x ≤ t := u.2.1
    have hv' : t ≤ (32 + (r.val:ℝ))*x + w := v.2.2
    have hw : w < x := u.1
    linarith [mul_le_mul_of_nonneg_right hlt' hx.le]
  exact ⟨le_antisymm (aux a b) (aux b a),rfl⟩

theorem rare {V w t : ℝ} (hv : 0 < V) (gap : Fin 8 → Bool)
    (hg : ∀ j, gap j = true → ∃ h, InGap V w t j h) :
    (∑ j, if gap j then (1:ℝ)/8 else 0) ≤ 1/8 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (univ.filter (fun j => gap j = true)).card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    obtain ⟨h,ha⟩ := hg j (mem_filter.mp hj).2
    obtain ⟨l,hb⟩ := hg k (mem_filter.mp hk).2
    exact (unique hv ha hb).1
  exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast hc)

end EightSchedules
#print axioms EightSchedules.unique
#print axioms EightSchedules.rare
