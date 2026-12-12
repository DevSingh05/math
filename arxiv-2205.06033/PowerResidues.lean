import Mathlib

/-! The finite-field assertion needed for Binner–Gupta–Upreti, Question 12.
Any diagonal form of degree d in d variables with all coefficients nonzero
represents every element of a prime field. -/

open Finset
open scoped Pointwise

namespace PowerResidues
variable {p d : ℕ} [Fact p.Prime]

private def values (d : ℕ) (a : ZMod p) : Finset (ZMod p) :=
  univ.image fun x : ZMod p => a*x^d

private lemma zero_mem (hd : 0 < d) (a : ZMod p) : 0 ∈ values d a :=
  mem_image.mpr ⟨0,mem_univ _,by simp [zero_pow hd.ne']⟩

private lemma large_image (hd : 0 < d) {a : ZMod p} (ha : a ≠ 0) :
    p-1 ≤ ((values d a).card-1)*d := by
  let S := (values d a).erase 0
  let roots := fun b : ZMod p => Polynomial.nthRootsFinset d (b/a)
  have cover : (univ : Finset (ZMod p)).erase 0 ⊆ S.biUnion roots := by
    intro x hx
    have hx' := (mem_erase.mp hx).1
    refine mem_biUnion.mpr ⟨a*x^d, mem_erase.mpr ⟨mul_ne_zero ha (pow_ne_zero _ hx'),
      mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩, ?_⟩
    rw [show roots (a*x^d) = Polynomial.nthRootsFinset d (a*x^d/a) from rfl,
      Polynomial.mem_nthRootsFinset hd]
    field_simp
  calc
    p-1 = ((univ : Finset (ZMod p)).erase 0).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    _ ≤ (S.biUnion roots).card := card_le_card cover
    _ ≤ ∑ b ∈ S, (roots b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ S, d := by
      apply sum_le_sum
      intro b _
      dsimp only [roots]
      rw [Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d (b/a))
    _ = _ := by simp [S,card_erase_of_mem (zero_mem hd a)]

private def sums (d : ℕ) (a : ℕ → ZMod p) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | n+1 => sums d a n + values d (a n)

private lemma lower (hd : 0 < d) (a : ℕ → ZMod p) (n : ℕ)
    (ha : ∀ i < n, a i ≠ 0) :
    0 ∈ sums d a n ∧
      (sums d a n).card = p ∨ 0 ∈ sums d a n ∧ n*(p-1) ≤ ((sums d a n).card-1)*d := by
  induction n with
  | zero => right; simp [sums]
  | succ n ih =>
    have ih' := ih fun i hi => ha i (by omega)
    have hzero : 0 ∈ sums d a n := ih'.elim And.left And.left
    have hnext : 0 ∈ sums d a (n+1) := by
      rw [sums]
      exact mem_add.mpr ⟨0,hzero,0,zero_mem hd _,zero_add _⟩
    have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) ⟨0,hzero⟩ ⟨0,zero_mem hd (a n)⟩
    change min p ((sums d a n).card + (values d (a n)).card - 1) ≤ (sums d a (n+1)).card at hcd
    have upper : (sums d a (n+1)).card ≤ p := by
      simpa [ZMod.card] using card_le_univ (sums d a (n+1))
    by_cases full : (sums d a (n+1)).card = p
    · exact Or.inl ⟨hnext,full⟩
    right
    refine ⟨hnext,?_⟩
    have hs := card_pos.mpr (show (sums d a n).Nonempty from ⟨0,hzero⟩)
    have hv := card_pos.mpr (show (values d (a n)).Nonempty from ⟨0,zero_mem hd _⟩)
    have small := (min_le_iff.mp hcd).resolve_left (not_le.mpr (lt_of_le_of_ne upper full))
    have hsum : ((sums d a n).card-1) + ((values d (a n)).card-1) ≤
        (sums d a (n+1)).card-1 := by omega
    have hr := large_image hd (ha n (by omega))
    have hl := ih'.resolve_left (by rintro ⟨_,h⟩; omega)
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add hl.2 hr).trans (by simpa [Nat.add_mul] using Nat.mul_le_mul_right d hsum)

private lemma realize (a : ℕ → ZMod p) (n : ℕ) (y : ZMod p) (hy : y ∈ sums d a n) :
    ∃ x : ℕ → ZMod p, ∑ i ∈ range n, a i * (x i)^d = y := by
  induction n generalizing y with
  | zero =>
    simp [sums] at hy
    exact ⟨fun _ => 0,by simp [hy]⟩
  | succ n ih =>
    rw [sums] at hy
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx⟩ := ih v hv
    refine ⟨Function.update x n z, ?_⟩
    rw [sum_range_succ,Function.update_self,←hx]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem diagonal (hd : 0 < d) (a : ℕ → ZMod p) (ha : ∀ i < d, a i ≠ 0)
    (y : ZMod p) : ∃ x : ℕ → ZMod p, ∑ i ∈ range d, a i * (x i)^d = y := by
  have h := lower hd a d ha
  have hp := (Fact.out : p.Prime).two_le
  have hcard : (sums d a d).card = Fintype.card (ZMod p) := by
    rw [ZMod.card]
    rcases h with h|h
    · exact h.2
    have hh := h.2
    rw [Nat.mul_comm d] at hh
    have hlow := Nat.le_of_mul_le_mul_right hh hd
    have hu := card_le_univ (sums d a d)
    rw [ZMod.card] at hu
    omega
  exact realize a d y (by rw [eq_univ_of_card _ hcard]; exact mem_univ _)

#print axioms diagonal
end PowerResidues
