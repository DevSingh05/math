import OMAStatements.S_oeis_a399325

namespace SevenPreimages
open OMA.S_oeis_a399325

theorem remove_twos (a y : ℕ) : step^[a] (2^a*y) = y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have h : step (2^a*2*y) = 2^a*y := by
      rw [show 2^a*2*y = 2*(2^a*y) by ring]
      simp [step]
    rw [h, ih]

theorem inverse_edge {a y v : ℕ} (ha : 0<a) (edge : 7*v+1 = 2^a*y) :
    v%2=1 ∧ step^[a+1] v = y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h : 7*v+1 = 2*(2^k*y) := by rw [edge, pow_succ]; ring
  have hv : v%2=1 := by omega
  refine ⟨hv,?_⟩
  rw [Function.iterate_succ_apply, show step v = 7*v+1 by simp [step,hv], edge, remove_twos]

theorem child_reaches_one {a y v : ℕ} (ha : 0<a) (edge : 7*v+1=2^a*y)
    (hy : ReachesOne y) : ReachesOne v := by
  obtain ⟨k,hk⟩ := hy
  exact ⟨k+(a+1), by rw [Function.iterate_add_apply, (inverse_edge ha edge).2, hk]⟩

theorem seed : ReachesOne 9 := by
  apply child_reaches_one (a:=6) (y:=1) (by decide) (by decide)
  exact ⟨0,rfl⟩

#print axioms child_reaches_one
#print axioms seed
end SevenPreimages
