import PowerResidues

/-! Question 12 in multiplicity coordinates. U lists the unrestricted sizes
common to both families. A lists the d restricted sizes, with d = |V|-1.
On the right the coordinates for A are the nonnegative d-th roots of
the multiplicities. The remaining part size is the prime p. -/
namespace PowerFrequency
open Finset

variable {p r d s : ℕ} [Fact p.Prime]

def weight (U : Fin r → ℕ) (x : Fin r → ℕ) := ∑ i, U i * x i

def restricted (A : ℕ → ℕ) (d : ℕ) (z : Fin d → ℕ) :=
  ∑ i : Fin d, A i.val * z i ^ d

def LeftParts (s : ℕ) (U : Fin r → ℕ) (N : ℕ) :=
  {x : (Fin r → ℕ) × ℕ // 0 < x.2 ∧ weight U x.1 + s*x.2 = N}

def RightParts (p d : ℕ) (A : ℕ → ℕ) (U : Fin r → ℕ) (N : ℕ) :=
  {y : (Fin r → ℕ) × (Fin d → ℕ) × ℕ //
    weight U y.1 + restricted A d y.2.1 + p*y.2.2 = N}

private def pack (p : ℕ) (x : Fin r → ℕ) := fun i => p*(x i/(2*p))

omit [Fact p.Prime] in
private lemma half (U x : Fin r → ℕ) :
    2 * weight U (pack p x) ≤ weight U x := by
  unfold weight
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  calc
    2 * (U i * pack p x i) = U i * (2*p * (x i/(2*p))) := by unfold pack; ring
    _ ≤ U i * x i := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

private lemma modZero (U x : Fin r → ℕ) :
    (weight U (pack p x) : ZMod p) = 0 := by
  simp [weight,pack,Nat.cast_sum]

private lemma fill {N cost : ℕ} (h : cost ≤ N)
    (hm : (cost : ZMod p) = (N : ZMod p)) : cost + p*((N-cost)/p) = N := by
  have hdiv := (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm)
  rw [Nat.mul_div_cancel' hdiv, Nat.add_sub_of_le h]

private lemma unpack (x y : Fin r → ℕ) (he : pack p x = pack p y)
    (hr : ∀ i, x i % (2*p) = y i % (2*p)) : x = y := by
  have hp := (Fact.out : p.Prime).pos
  funext i
  have hq : x i / (2*p) = y i / (2*p) :=
    Nat.eq_of_mul_eq_mul_left hp (congrFun he i)
  have h := Nat.mod_add_div (x i) (2*p)
  rw [hr i,hq,Nat.mod_add_div] at h
  exact h.symm

/-- An injection for each sufficiently large N. Common part multiplicities
are compressed by a factor of at least two. Their remainders are stored
in the quotient by p of a restricted multiplicity root. -/
theorem question12 (hs : 0 < s) (hd : 0 < d) (A : ℕ → ℕ) (U : Fin r → ℕ)
    (ha : ∀ i < d, (A i : ZMod p) ≠ 0) :
    ∃ M : ℕ, ∀ N ≥ M, Nonempty (LeftParts s U N ↪ RightParts p d A U N) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let C := Fintype.card (Fin r → Fin (2*p))
  let enc : (Fin r → Fin (2*p)) ≃ Fin C := Fintype.equivFin _
  let rem := fun x : Fin r → ℕ => fun i => (⟨x i % (2*p),Nat.mod_lt _ (by positivity)⟩ : Fin (2*p))
  let code := fun x : Fin r → ℕ => (enc (rem x)).val
  let bound := ∑ i : Fin d, A i.val * (p*C)^d
  refine ⟨2*bound, ?_⟩
  intro N hN
  obtain ⟨roots, hr⟩ := PowerResidues.diagonal hd (fun i => (A i : ZMod p)) ha (N : ZMod p)
  let z := fun (x : Fin r → ℕ) (i : Fin d) => (roots i.val).val + p*code x
  have hz (x : Fin r → ℕ) : restricted A d (z x) ≤ bound := by
    apply sum_le_sum
    intro i _
    have hc : code x + 1 ≤ C := (enc (rem x)).isLt
    have hm := Nat.mul_le_mul_left p hc
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hlt := (roots i.val).val_lt
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp [z]
    omega
  have hmod (x : Fin r → ℕ) : (restricted A d (z x) : ZMod p) = (N : ZMod p) := by
    rw [← hr, ← Fin.sum_univ_eq_sum_range (fun i => (A i : ZMod p) * roots i ^ d)]
    simp [restricted,z,Nat.cast_sum]
  let cost := fun x => weight U (pack p x) + restricted A d (z x)
  have hcost (x : LeftParts s U N) : cost x.val.1 + p*((N-cost x.val.1)/p) = N := by
    apply fill
    · have h₁ := half (p:=p) U x.val.1
      have h₂ := hz x.val.1
      have h₃ := x.property.2
      dsimp [cost]
      omega
    · simp only [cost,Nat.cast_add,modZero,zero_add,hmod]
  let send : LeftParts s U N → RightParts p d A U N := fun x =>
    ⟨(pack p x.val.1,z x.val.1,(N-cost x.val.1)/p),hcost x⟩
  refine ⟨⟨send, ?_⟩⟩
  intro x y h
  have he : pack p x.val.1 = pack p y.val.1 := congrArg (fun w => w.val.1) h
  have hroot : z x.val.1 ⟨0,hd⟩ = z y.val.1 ⟨0,hd⟩ :=
    congrArg (fun w => w.val.2.1 ⟨0,hd⟩) h
  have hcode : code x.val.1 = code y.val.1 :=
    Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hroot)
  have heq := enc.injective (Fin.ext hcode)
  have hx := unpack _ _ he (fun i => congrArg Fin.val (congrFun heq i))
  have h1 := x.property.2.trans y.property.2.symm
  rw [hx] at h1
  exact Subtype.ext (Prod.ext hx (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel h1)))

#print axioms question12
end PowerFrequency
