import Mathlib.Tactic

namespace Collisions
open Finset

/-- At the third visit to one residue the step divides an earlier distance. -/
theorem activate {a e M : ℕ} {w : ℕ → ℕ} (hw : StrictMono w)
    {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hM : ∀ r s, r < s → s < k → w s - w r ∣ M)
    (hi : w i % e = a) (hj : w j % e = a) : e ∣ M := by
  have h : w j ≡ w i [MOD e] := hj.trans hi.symm
  have hd := (Nat.modEq_iff_dvd' (hw hij).le).mp h.symm
  exact hd.trans (hM i j hij hjk)

theorem two_before (S : Finset ℕ) {w M : ℕ → ℕ} {e a : ℕ}
    (hw : StrictMono w) (hM : ∀ k r s, r < s → s < k → w s - w r ∣ M k)
    (hmiss : ∀ i ∈ S, ¬ e ∣ M i) (hs : ∀ i ∈ S, w i % e = a) :
    S.card ≤ 2 := by
  classical
  by_contra! h
  let f := S.orderEmbOfFin rfl
  let i := f ⟨0, by omega⟩
  let j := f ⟨1, by omega⟩
  let k := f ⟨2, by omega⟩
  have hij : i < j := f.strictMono (show (⟨0, by omega⟩ : Fin S.card) < ⟨1, by omega⟩ from Nat.lt_succ_self _)
  have hjk : j < k := f.strictMono (show (⟨1, by omega⟩ : Fin S.card) < ⟨2, by omega⟩ from Nat.lt_succ_self _)
  have hi : i ∈ S := orderEmbOfFin_mem _ _ _
  have hj : j ∈ S := orderEmbOfFin_mem _ _ _
  have hk : k ∈ S := orderEmbOfFin_mem _ _ _
  exact hmiss k hk (activate hw hij hjk (hM k) (hs i hi) (hs j hj))

theorem early (S : Finset ℕ) (z : ℕ → ℤ) (hz : ∀ i, |z i| = 2) (hc : S.card ≤ 2) :
    |∑ i ∈ S, z i| ≤ 4 := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [hz,sum_const,nsmul_eq_mul]
  omega

theorem joined (head left right m : ℤ) (_hm : 1 ≤ m) (hh : |head| ≤ 4)
    (hl : -2 ≤ left ∧ left ≤ 2*m) (hr : -2 ≤ right ∧ right ≤ 2*m) :
    |head+(right-left)| ≤ 2*m+6 := by
  rw [abs_le] at hh ⊢
  omega

end Collisions
