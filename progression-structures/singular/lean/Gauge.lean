import Mathlib.Tactic

/-! The companion-block construction, the passage from a row
recurrence to an invariant block, the pole estimate, and an
upper triangular change of basis. Formal series and their field
operations are not constructed here. -/
namespace VerticalBlock
open Matrix Finset

section Companion
variable {K : Type*} [Field K] {m : ℕ}

noncomputable def companion (a : Fin (m+1) → K) (c : K) :
    Matrix (Fin (m+1)) (Fin (m+1)) K :=
  of (Fin.lastCases (motive := fun _ => Fin (m+1) → K)
      (fun j => -(a j / c)) (fun i => Pi.single i.succ 1))

theorem pivot (a : Fin (m+1) → K) (c : K) (i : Fin m) :
    (companion a c).row i.castSucc = Pi.single i.succ 1 := by
  funext j
  simp only [row_apply, companion, of_apply, Fin.lastCases_castSucc]

theorem ending (a : Fin (m+1) → K) (c : K) :
    (companion a c).row (Fin.last m) = fun j => -(a j / c) := by
  funext j
  simp only [row_apply, companion, of_apply, Fin.lastCases_last]

theorem companion_invertible (a : Fin (m+1) → K) (c : K)
    (ha : a 0 ≠ 0) (hc : c ≠ 0) : (companion a c).det ≠ 0 := by
  intro e
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have next (i : Fin m) : v i.succ = 0 := by
    have h' : (companion a c).row i.castSucc ⬝ᵥ v = 0 := congrFun h i.castSucc
    simpa only [pivot, single_dotProduct, one_mul] using h'
  have h' : (companion a c).row (Fin.last m) ⬝ᵥ v = 0 := congrFun h (Fin.last m)
  rw [ending, dotProduct, Fin.sum_univ_succ] at h'
  simp only [next, mul_zero, sum_const_zero, add_zero] at h'
  have hz : v 0 = 0 := (mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr (div_ne_zero ha hc))
  exact hv (funext (Fin.cases hz next))

theorem shifted_basis (σ : K ≃+* K) (i : Fin (m+1)) :
    (σ ∘ (Pi.single i 1 : Fin (m+1) → K)) = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [h]

/-- Starting in the first coordinate and repeatedly applying
v ↦ σ(v)B visits the standard rows in order. -/
theorem first_rows (σ : K ≃+* K) (a : Fin (m+1) → K) (c : K)
    (w : ℕ → Fin (m+1) → K)
    (init : w 0 = Pi.single 0 1)
    (step : ∀ i, w (i+1) = (σ ∘ w i) ᵥ* companion a c)
    (j : ℕ) (hj : j < m+1) :
    w j = Pi.single (⟨j,hj⟩ : Fin (m+1)) 1 := by
  induction j with
  | zero => exact init
  | succ i ih =>
    rw [step, ih (by omega), shifted_basis, single_vecMul, one_smul]
    exact pivot a c ⟨i,by omega⟩

theorem leading_equation (σ : K ≃+* K) (a : Fin (m+1) → K) (c : K)
    (hc : c ≠ 0) (w : ℕ → Fin (m+1) → K)
    (init : w 0 = Pi.single 0 1)
    (step : ∀ i, w (i+1) = (σ ∘ w i) ᵥ* companion a c) :
    (∑ i : Fin (m+1), a i • w i.val) + c • w (m+1) = 0 := by
  have last : w (m+1) = fun j => -(a j / c) := by
    rw [step, first_rows σ a c w init step m (by omega), shifted_basis, single_vecMul, one_smul]
    exact ending a c
  rw [last]
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, first_rows σ a c w init step _ (Fin.isLt _),
    Pi.zero_apply, smul_eq_mul, Fin.eta]
  simp [Pi.single_apply]
  field_simp
  ring

end Companion

section Block
variable {K : Type*} [Field K] {n m : ℕ}

theorem matrix_step (σ : K ≃+* K) (B : Matrix (Fin m) (Fin m) K)
    (C : ℕ → Matrix (Fin m) (Fin m) K)
    (e : ∀ i, C (i+1) = (C i).map σ * B) (f : Fin m → K) (i : ℕ) :
    let w := fun k => (σ^[k] ∘ f) ᵥ* C k
    w (i+1) = (σ ∘ w i) ᵥ* B := by
  have h : σ ∘ ((σ^[i] ∘ f) ᵥ* C i) = (σ^[i+1] ∘ f) ᵥ* (C i).map σ := by
    rw [Function.iterate_succ', Function.comp_assoc]
    exact funext (σ.toRingHom.map_vecMul (C i) (σ^[i] ∘ f))
  dsimp only
  rw [h, vecMul_vecMul, e]

/-- From w_i = σ^i(f) C_i satisfying the row recurrence obtain
independent columns transformed by B. -/
theorem block (σ : K ≃+* K) (D : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin m) (Fin m) K)
    (r : ℕ → Fin n → K) (w : ℕ → Fin m → K)
    (rstep : ∀ i, r (i+1) = (σ ∘ r i) ᵥ* D)
    (wstep : ∀ i, w (i+1) = (σ ∘ w i) ᵥ* B)
    (hr : (of (fun i : Fin n => r i.val)).det ≠ 0)
    (hw : Function.Injective (of (fun i : Fin n => w i.val)).mulVec)
    (b : Fin n → K)
    (rrec : r n = b ᵥ* of (fun i : Fin n => r i.val))
    (wrec : w n = b ᵥ* of (fun i : Fin n => w i.val)) :
    ∃ Y : Matrix (Fin n) (Fin m) K, LinearIndependent K Y.col ∧ D * Y = Y.map σ * B := by
  let A := of (fun i : Fin n => r i.val)
  let P := of (fun i : Fin n => w i.val)
  let Y := A⁻¹ * P
  have hy : A * Y = P := by
    rw [show Y = A⁻¹ * P from rfl, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),
      Matrix.one_mul]
  have hlin : Function.Injective Y.mulVec := by
    intro x y e
    apply hw
    change P *ᵥ x = P *ᵥ y
    have E := congrArg (fun z => A *ᵥ z) e
    change A *ᵥ (Y *ᵥ x) = A *ᵥ (Y *ᵥ y) at E
    rw [mulVec_mulVec, mulVec_mulVec, hy] at E
    exact E
  have value (i : ℕ) (hi : i ≤ n) : r i ᵥ* Y = w i := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [rrec, vecMul_vecMul]
      change b ᵥ* (A * Y) = w _
      rw [hy]
      exact wrec.symm
    · exact congrArg (fun T : Matrix (Fin n) (Fin m) K => T.row ⟨i,hi⟩) hy
  refine ⟨Y, mulVec_injective_iff.mp hlin, ?_⟩
  have hs : (σ.toRingHom.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ σ.injective).mpr hr
  have row (i : Fin n) : (σ ∘ r i.val) ᵥ* (D * Y) = (σ ∘ r i.val) ᵥ* (Y.map σ * B) := by
    have mapval : (σ ∘ r i.val) ᵥ* Y.map σ = σ ∘ w i.val := by
      rw [← value i.val i.isLt.le]
      exact (funext (σ.toRingHom.map_vecMul Y (r i.val))).symm
    rw [← vecMul_vecMul, ← rstep, value _ i.isLt, ← vecMul_vecMul, mapval, ← wstep]
  ext i j
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hs
    (a₁ := (D * Y).col j) (a₂ := (Y.map σ * B).col j)
    (funext fun k => congrFun (row k) j)) i

end Block

section Rank
variable {R K F : Type*} [CommRing R] [Field K] [Field F] {n m : ℕ}

/-- The horizontal constant-term map sends a scaled minor to the
identity. That minor is then nonsingular over the series field. -/
theorem at_origin (ev : R →+* K) (inc : R →+* F) (hi : Function.Injective inc)
    (Q : Matrix (Fin m) (Fin m) R) (h : ev.mapMatrix Q = 1) :
    (inc.mapMatrix Q).det ≠ 0 := by
  rw [← RingHom.map_det]
  apply (map_ne_zero_iff _ hi).mpr
  intro hz
  have q := ev.map_det Q
  rw [hz,h,map_zero,det_one] at q
  exact zero_ne_one q

/-- A nonsingular minor after scaling the selected rows implies
independence of all columns of the prescribed rectangular matrix. -/
theorem selected_rows (P : Matrix (Fin n) (Fin m) K)
    (Q : Matrix (Fin m) (Fin m) K) (hq : Q.det ≠ 0)
    (u : Fin m → K) (r : Fin m → Fin n)
    (h : ∀ i j, Q i j = u i * P (r i) j) :
    Function.Injective P.mulVec := by
  have q (x : Fin m → K) (i : Fin m) :
      (Q *ᵥ x) i = u i * (P *ᵥ x) (r i) := by
    simp only [mulVec, dotProduct, h, mul_sum, mul_assoc]
  intro x y e
  apply Matrix.mulVec_injective_of_det_ne_zero hq
  funext i
  rw [q,q,e]

end Rank

section Costs

theorem scale_gap {A b : ℝ} (h : b < A) (b1 : 1 ≤ b) (i : ℕ) :
    A-b ≤ A^(i+1)-b^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := one_le_pow₀ b1 (n := i+1)
    rw [pow_succ A (i+1), pow_succ b (i+1)]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ A by linarith),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ A-b by linarith)]

/-- On a positive mesh with minimum t, the excess of horizontal
over vertical growth absorbs two constant pole-order costs. -/
theorem pole_budget {A b C L t q j k : ℝ} (h : b < A) (b1 : 1 ≤ b)
    (cl : L ≤ C) (c0 : 0 ≤ C) (j0 : 0 ≤ j) (k0 : 0 ≤ k)
    (t0 : 0 < t) (tq : t ≤ q) (hc : 2*L ≤ C*(A-b)*t) (i : ℕ) :
    C*b^(i+1)*q + L*(2+j+k) ≤ C*(j + A^(i+1)*q + k) := by
  have px := mul_le_mul_of_nonneg_left (scale_gap h b1 i) c0
  have hy := mul_le_mul_of_nonneg_right px (le_trans t0.le tq)
  have hz := mul_le_mul_of_nonneg_left tq (show 0 ≤ C*(A-b) by
    exact mul_nonneg c0 (sub_nonneg.mpr h.le))
  linarith [mul_le_mul_of_nonneg_right cl (add_nonneg j0 k0)]

end Costs

section Coefficients

/-- Index positive exponents on a fixed mesh by n+1. Each contributing
input index is strictly smaller than the target index. -/
theorem mesh_index {q n j k scale : ℕ} (h : 2 ≤ scale)
    (ht : n+1 = j+scale*(q+1)+k) : q < n := by
  nlinarith

/-- Solve the coefficient equations of a causal operator by iteration
and retain every coefficient bound preserved by those equations.
Here A may, for instance, be a rectangular matrix over the field
of functions of the slower variable, and allowed n a pole bound. -/
theorem coefficients {A : Type*} [Zero A] (T : (ℕ → A) → ℕ → A)
    (allowed : ℕ → A → Prop)
    (earlier : ∀ i f g, (∀ j < i, f j = g j) → T f i = T g i)
    (bound : ∀ i f, (∀ j < i, allowed j (f j)) → allowed i (T f i)) :
    ∃ f, T f = f ∧ (∀ n, allowed n (f n)) ∧
      (∀ g, T g = g → g = f) ∧
      ∀ i k : ℕ, i < k → (T^[k] 0) i = f i := by
  let f := fun i => (T^[i+1] 0) i
  have stable (i k : ℕ) (hik : i < k) : (T^[k] 0) i = f i := by
    induction i using Nat.strong_induction_on generalizing k with
    | h i ih =>
      cases k with
      | zero => omega
      | succ k =>
        dsimp only [f]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        apply earlier
        intro j hj
        exact (ih j hj k (by omega)).trans (ih j hj i hj).symm
  have fix : T f = f := by
    funext i
    change T f i = (T^[i+1] 0) i
    rw [Function.iterate_succ_apply']
    exact earlier i _ _ (fun j hj => (stable j i hj).symm)
  refine ⟨f,fix,?_,?_,stable⟩
  · intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := bound i f ih
      rw [fix] at h
      exact h
  · intro g hg
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := earlier i g f ih
      rwa [hg,fix] at h

end Coefficients

section Change
variable {K : Type*} [Field K] {n m : ℕ}

theorem change (D : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K)
    (P Q R : Matrix (Fin n) (Fin m) K) :
    fromBlocks D Q 0 B * fromBlocks 1 P 0 1 =
    fromBlocks 1 R 0 1 * fromBlocks D (Q+D*P-R*B) 0 B := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [add_comm]

theorem cancellation (D : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K)
    (hd : D.det ≠ 0) (P Qhi Qlo R : Matrix (Fin n) (Fin m) K)
    (h : P = -(D⁻¹*Qhi) + D⁻¹*R*B) :
    (Qlo+Qhi)+D*P-R*B = Qlo := by
  rw [h, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  simp
end Change

#print axioms pivot
#print axioms ending
#print axioms companion_invertible
#print axioms shifted_basis
#print axioms first_rows
#print axioms leading_equation
#print axioms matrix_step
#print axioms block
#print axioms at_origin
#print axioms selected_rows
#print axioms scale_gap
#print axioms pole_budget
#print axioms mesh_index
#print axioms coefficients
#print axioms change
#print axioms cancellation
end VerticalBlock
