import Mathlib.Tactic

namespace Nonmultiples
/-- No other prime can give a large contribution on the same step. -/
theorem unique {p q r s : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : p*q = r*s) (hq : 0 < q) (hs : 0 < s)
    (h₁ : q < p) (h₂ : s < r) : p = r := by
  by_contra h
  have hn : ¬ p ∣ r := by
    intro hd
    rcases (Nat.dvd_prime hr).mp hd with he|he
    · exact hp.ne_one he
    · exact h he
  have hn' : ¬ r ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he|he
    · exact hr.ne_one he
    · exact h he.symm
  have ha : p ∣ r * s := eq ▸ dvd_mul_right p q
  have hb : r ∣ p*q := eq.symm ▸ dvd_mul_right r s
  have hu := Nat.le_of_dvd hs ((hp.dvd_mul.mp ha).resolve_left hn)
  have hv := Nat.le_of_dvd hq ((hr.dvd_mul.mp hb).resolve_left hn')
  omega

theorem force_partner {d p P N w m : ℕ} (hp : p.Prime) (hn : ¬ p ∣ d)
    (h : d ∣ P-w) {v : ℕ} (factor : P-w = p^v*m)
    (hit : N ≡ P [MOD m]) : N ≡ P [MOD d] := by
  rw [factor] at h
  have hc := Nat.Coprime.pow_right v (hp.coprime_iff_not_dvd.mpr hn).symm
  exact Nat.ModEq.of_dvd (hc.dvd_of_dvd_mul_left h) hit

/-- The last preceding pair may be complete, negative only, or positive
    only. The positive-only case requires total zero before the pair. -/
def Seen (v : ℤ) (a b : Bool) (x : ℤ) : Prop :=
  x = 0 ∨ x = v ∨ x = v + (if a then 1 else 0) ∨
  x = v + (if a then 1 else 0) - (if b then 1 else 0) ∨
  x = v + (if a then 1 else 0) - (if b then 1 else 0) + 1

theorem four {a b : Bool} {v x y : ℤ} (hv : |v| ≤ 1)
    (h : a = true → b = false → v = 0) (hx : Seen v a b x) (hy : Seen v a b y) :
    |2*(x-y)| ≤ 4 := by
  rw [abs_le] at hv ⊢
  cases a <;> cases b <;> simp [Seen] at hx hy h <;> omega

theorem isolated {m u v : ℤ} (h : (0 ≤ u ∧ u ≤ m ∧ 0 ≤ v ∧ v ≤ m) ∨
    (-m ≤ u ∧ u ≤ 0 ∧ -m ≤ v ∧ v ≤ 0)) :
    |2*(v-u)| ≤ 2*m := by rw [abs_le]; omega

end Nonmultiples
