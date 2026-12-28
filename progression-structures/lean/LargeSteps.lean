import Robust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forcing a violation beyond a prescribed step
All indices are zero-based. A finite interval consists of the sites below L.
The sum is split into its even and odd positions while keeping every site
inside the same interval. -/
namespace Towers.LargeSteps
open Width Gap Chain Tiling Obstruction

theorem split (x : ℕ → ℤ) (q a n : ℕ) :
    ∃ j k : ℕ, 2*j ≤ n+1 ∧ 2*k ≤ n ∧
    (readAP x q a n).sum = (readAP x (2*q) a j).sum +
      (readAP x (2*q) (a+q) k).sum := by
  induction n generalizing a with
  | zero => exact ⟨0,0,by decide,by decide,by simp [readAP]⟩
  | succ n ih =>
    obtain ⟨j,k,hj,hk,he⟩ := ih (a+q)
    refine ⟨k+1,j,by omega,by omega,?_⟩
    rw [readAP, List.sum_cons, he, readAP, List.sum_cons,
        show a+q+q = a+2*q by omega]
    omega

theorem comparison (v w : ℤ) (C q : ℕ) (hv : v.natAbs ^ 2 ≤ C*(2*q))
    (hw : w.natAbs ^ 2 ≤ C*(2*q)) :
    (v+w).natAbs ^ 2 ≤ (8*C)*q := by
  have hh := Nat.pow_le_pow_left (Int.natAbs_add_le v w) 2
  apply hh.trans
  rcases le_total v.natAbs w.natAbs with h | h
  · have e := Nat.pow_le_pow_left (Nat.add_le_add_right h w.natAbs) 2
    nlinarith
  · have e := Nat.pow_le_pow_left (Nat.add_le_add_left h v.natAbs) 2
    nlinarith

def Local (x : ℕ → ℤ) (L C d : ℕ) : Prop :=
  ∀ q, d ≤ q → 0 < q → ∀ a n, a+n*q ≤ L+q →
    (readAP x q a n).sum.natAbs ^ 2 ≤ C*q

theorem descend {x : ℕ → ℤ} {L C d : ℕ} (h : Local x L C (d+1)) :
    Local x L (8*C) d := by
  intro q hd hq a n hn
  obtain ⟨j,k,hj,hk,he⟩ := split x q a n
  have hu : d+1 ≤ 2*q := by omega
  have l : a+j*(2*q) ≤ L+2*q := by
    have h1 := Nat.mul_le_mul_right q hj
    rw [Nat.add_mul, one_mul] at h1
    rw [← mul_assoc, mul_comm j 2]
    omega
  have r : a+q+k*(2*q) ≤ L+2*q := by
    have h1 := Nat.mul_le_mul_right q hk
    rw [← mul_assoc, mul_comm k 2]
    omega
  rw [he]
  exact comparison _ _ _ _ (h _ hu (by omega) a j l) (h _ hu (by omega) _ k r)

theorem extend (x : ℕ → ℤ) (L C d : ℕ) (h : Local x L C d) :
    Local x L (8^d*C) 0 := by
  induction d generalizing C with
  | zero => simpa using h
  | succ d ih =>
    have hh := ih _ (descend h)
    rwa [pow_succ, mul_assoc]

/-- A single witness with arbitrarily large multiplier and arbitrarily
large step, conditional on the qualitative aligned-block theorem. -/
theorem far {x : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}
    (F : Family x W R B) (ht : ∀ n, Tail x (W n)) (input : AlignedInput x) (C d : ℕ) :
    ∃ q, d ≤ q ∧ 0 < q ∧ ∃ a n, C*q < (readAP x q a n).sum.natAbs ^ 2 := by
  obtain ⟨q,hq,a,n,hn⟩ := two_words F ht input (8^d*C)
  by_contra! h
  have hh : Local x (a+n*q) C d := fun s hs hp b m _ => h s hs hp b m
  exact Nat.not_le_of_gt hn (extend _ _ _ _ hh q (Nat.zero_le _) hq a n (by omega))


/-- Hamming separation also holds for a step cutoff on the same finite sites. -/
theorem robust_far {z : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}
    (F : Family z W R B) (input : ∀ x, Finite.Sign x → AlignedInput x) (C d : ℕ) :
    ∃ H L : ℕ, 0 < L ∧ ∀ m, H ≤ m → ∀ (p : List Bool) (x : ℕ → ℤ),
      Finite.Sign x → Local x (readTiles (W m) p).length C d →
      (readTiles (W m) p).length ≤ Finite.errors x 0 (readTiles (W m) p) * L := by
  obtain ⟨H,L,hL,h⟩ := Finite.robust F input (8^d*C)
  refine ⟨H,L,hL,?_⟩
  intro m hm p x hs hw
  exact h m hm p x hs (fun q hq a n hn =>
    extend _ _ _ _ hw q (Nat.zero_le _) hq a n (by omega))

#print axioms split
#print axioms comparison
#print axioms descend
#print axioms extend
#print axioms far
#print axioms robust_far
end Towers.LargeSteps
