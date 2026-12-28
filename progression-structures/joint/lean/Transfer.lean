import Mathlib.Tactic

/-! Exact integration in an abelian group of local functions modulo
periodic functions. The no-divisibility hypothesis is stated on the
quotient by the first difference. -/
namespace Transfer
open Finset

variable {M : Type*} [AddCommGroup M] (U : M →+ M)

def diff (n : ℕ) (x : M) : M := U^[n] x - x

def allSteps (x : M) : Prop := ∀ n : ℕ, 0 < n → ∃ y, diff U n y = x

theorem telescopes (n m : ℕ) (y : M) :
    diff U n (∑ j ∈ range m, U^[n*j] y) = diff U (n*m) y := by
  induction m with
  | zero =>
    have hz (a : ℕ) : U^[a] 0 = 0 := by
      induction a with
      | zero => rfl
      | succ a ih => simp [Function.iterate_succ_apply', ih]
    simp [diff, hz]
  | succ m ih =>
    have add (a : ℕ) (x z : M) : U^[a] (x+z) = U^[a] x + U^[a] z := by
      induction a with
      | zero => rfl
      | succ a h => simp [Function.iterate_succ_apply', h]
    unfold diff at *
    rw [sum_range_succ, add, Nat.mul_succ, Nat.add_comm (n*m) n, Function.iterate_add_apply]
    rw [add_sub_add_comm, ih]
    abel

def NoDivision : Prop :=
  ∀ z : M, (∀ n : ℕ, 0 < n → ∃ w v : M, z = n • w + diff U 1 v) →
    ∃ v, diff U 1 v = z

theorem divide (y x : M) (h : allSteps U x) (d : ℕ) (hd : 0 < d)
    (hy : diff U d y = x) (hi : Function.Injective (diff U d))
    (hr : NoDivision U) : ∃ z, diff U 1 z = y := by
  apply hr y
  intro m hm
  obtain ⟨w,hw⟩ := h _ (Nat.mul_pos hd hm)
  have he : y = ∑ j ∈ range m, U^[d*j] w := hi (by rw [hy,telescopes,hw])
  let c (j : ℕ) := ∑ a ∈ range (d*j), U^[a] w
  have aux (j : ℕ) : diff U 1 (c j) = U^[d*j] w - w := by
    simpa [diff,c] using telescopes U 1 (d*j) w
  refine ⟨w, ∑ j ∈ range m, c j, ?_⟩
  have hh : diff U 1 (∑ j ∈ range m, c j) = ∑ j ∈ range m, diff U 1 (c j) := by
    simp [diff, sum_sub_distrib]
  rw [hh, he]
  simp only [aux, sum_sub_distrib, sum_const, card_range]
  abel

theorem lower (hr : NoDivision U)
    (hi : ∀ n : ℕ, 0 < n → Function.Injective (diff U n))
    (x : M) (h : allSteps U x) :
    ∃ z, diff U 1 z = x ∧ allSteps U z := by
  obtain ⟨z, hz⟩ := h 1 one_pos
  refine ⟨z, hz, ?_⟩
  intro n hn
  obtain ⟨y,hy⟩ := h n hn
  obtain ⟨v,hv⟩ := divide U y x h n hn hy (hi n hn) hr
  refine ⟨v, hi 1 one_pos ?_⟩
  rw [hz, ← hy, ← hv]
  have sub (a : ℕ) (b c : M) : U^[a] (b-c) = U^[a] b - U^[a] c := by
    induction a with
    | zero => rfl
    | succ a ih => simp [Function.iterate_succ_apply', ih]
  have comm : U^[1] (U^[n] v) = U^[n] (U^[1] v) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  unfold diff
  rw [sub, sub, comm]
  abel

theorem towers (hr : NoDivision U)
    (hi : ∀ n : ℕ, 0 < n → Function.Injective (diff U n))
    (x : M) (h : allSteps U x) (k : ℕ) :
    ∃ z, (diff U 1)^[k] z = x ∧ allSteps U z := by
  induction k with
  | zero => exact ⟨x,rfl,h⟩
  | succ k ih =>
    obtain ⟨v,hv,ha⟩ := ih
    obtain ⟨u,hu,hb⟩ := lower U hr hi v ha
    exact ⟨u, by rw [Function.iterate_succ_apply,hu,hv],hb⟩

end Transfer

#print axioms Transfer.telescopes
#print axioms Transfer.divide
#print axioms Transfer.lower
#print axioms Transfer.towers
