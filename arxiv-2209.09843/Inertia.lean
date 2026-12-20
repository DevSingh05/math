import Mathlib

/-! Local support lemmas for the inertia criterion.
A block of the common quotient is indexed from 0 to d. -/

namespace DiceInertia

/-- No cancellation at the middle of two distinct quadratic products. -/
theorem middle {K : Type*} [Field K] (a b l w : K) (h : a ≠ b)
    (hs : l + a*w = 0 ↔ l + b*w = 0) (hw : w ≠ 0) :
    l + a*w ≠ 0 := by
  intro e
  have h' := hs.mp e
  have hv : (a-b)*w = 0 := by linear_combination e - h'
  exact h (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hw))

/-- If an integer interval of positions starts and ends occupied
and has no consecutive empty positions, adding {0,1} fills it. -/
theorem fill {s : Set ℕ} {n : ℕ} (h0 : 0 ∈ s) (hn : n ∈ s)
    (hs : ∀ i, i < n → i ∈ s ∨ i+1 ∈ s)
    (j : ℕ) (hj : j ≤ n+1) :
    ∃ t ∈ s, ∃ i : ℕ, i ≤ 1 ∧ t+i=j := by
  by_cases h : j=0
  · exact ⟨0,h0,0,by omega,by omega⟩
  by_cases e : j=n+1
  · exact ⟨n,hn,1,by omega,by omega⟩
  rcases hs (j-1) (by omega) with ha|ha
  · exact ⟨j-1,ha,1,by omega,by omega⟩
  · exact ⟨j-1+1,ha,0,by omega,by omega⟩

/-- Two block supports having the required endpoints give a full sum interval. -/
theorem block_pair {s t : Set ℕ} {m n : ℕ}
    (s0 : 0 ∈ s) (s1 : 1 ∈ s) (sm : m ∈ s)
    (tn : n ∈ t) (tn' : n-1 ∈ t) (t0 : 0 ∈ t) (hpos : 1 ≤ n)
    (hs : ∀ i, i < m → i ∈ s ∨ i+1 ∈ s)
    (ht : ∀ i, i < n → i ∈ t ∨ i+1 ∈ t)
    (j : ℕ) (hj : j ≤ m+n) : ∃ u ∈ s, ∃ v ∈ t, u+v=j := by
  by_cases h : j ≤ n+1
  · obtain ⟨v,hv,u,hu,e⟩ := fill t0 tn ht j h
    have hu' : u ∈ s := by
      rcases (show u=0 ∨ u=1 by omega) with h'|h'
      · exact h'.symm ▸ s0
      · exact h'.symm ▸ s1
    exact ⟨u,hu',v,hv,by omega⟩
  · obtain ⟨u,hu,v,hv,e⟩ := fill s0 sm hs (j-(n-1)) (by omega)
    rcases (show v=0 ∨ v=1 by omega) with h'|h'
    · exact ⟨u,hu,n-1,tn',by omega⟩
    · exact ⟨u,hu,n,tn,by omega⟩

/-- At most half of a multiplicity slice in one residue class can leave. -/
theorem moved_bound (n old kept : ℕ) (h : old ≤ n) (h' : 2*old ≤ n+kept) :
    old-kept ≤ n/2 := by omega

/-- The elementary comparison with the derivative gcd contribution. -/
theorem gcd_bound (e n : ℕ) (he : 1 ≤ e) : e*(n/2) ≤ e*n - 1 ∨ n = 0 := by
  by_cases h : n=0
  · exact Or.inr h
  left
  have := Nat.mul_le_mul_left e (show n/2+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

#print axioms middle
#print axioms fill
#print axioms block_pair
#print axioms moved_bound
#print axioms gcd_bound
end DiceInertia
