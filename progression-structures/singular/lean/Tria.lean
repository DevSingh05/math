import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext

/-! Finite algebra and the contraction argument for Section 3.
The fixed field is supplied as an infinite set of fixed coefficients.
The series field and its specialization are not constructed here. -/
namespace LatticeTriangular
open Matrix Finset

section Rows
variable {K : Type*} [Field K] {k : ℕ}

/-- Prescribe the rows independently before specializing to constants.
The matrices can be different invertible products in the different rows. -/
theorem interpolate (z : Fin k → K) (hz : Function.Injective z)
    (P : Fin k → Matrix (Fin k) (Fin k) K) (hp : ∀ i, (P i).det ≠ 0)
    (B : Matrix (Fin k) (Fin k) K) :
    ∃ t : Fin k × Fin k → K, ∀ i,
      (fun j => ∑ a : Fin k, z i ^ a.val * t (a,j)) ᵥ* P i = B.row i := by
  let Y : Matrix (Fin k) (Fin k) K := Matrix.of fun i => B.row i ᵥ* (P i)⁻¹
  let V := vandermonde z
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz)
  refine ⟨fun a => (V⁻¹ * Y) a.1 a.2, fun i => ?_⟩
  have he : (fun j => ∑ a : Fin k, z i ^ a.val * (V⁻¹ * Y) a j) = Y.row i := by
    change (V * (V⁻¹ * Y)).row i = Y.row i
    rw [← mul_assoc, V.mul_nonsing_inv hv, one_mul]
  dsimp only
  rw [he]
  change B.row i ᵥ* (P i)⁻¹ ᵥ* P i = _
  rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hp i)), vecMul_one]

/-- For some list of constants, evaluating at the distinct points and
multiplying by the row products gives an invertible matrix. -/
theorem constants (z : Fin k → K) (hz : Function.Injective z)
    (P : Fin k → Matrix (Fin k) (Fin k) K) (hp : ∀ i, (P i).det ≠ 0)
    (S : Set K) (hs : S.Infinite) :
    ∃ t : Fin k × Fin k → K, (∀ a, t a ∈ S) ∧
      (Matrix.of (fun i =>
        (fun j => ∑ a : Fin k, z i ^ a.val * t (a,j)) ᵥ* P i)).det ≠ 0 := by
  let R := MvPolynomial (Fin k × Fin k) K
  let B : Matrix (Fin k) (Fin k) R := Matrix.of fun i =>
    (fun j => ∑ a : Fin k, MvPolynomial.C (z i ^ a.val) * MvPolynomial.X (a,j)) ᵥ*
      (P i).map MvPolynomial.C
  have eval (t : Fin k × Fin k → K) :
      MvPolynomial.eval t B.det =
      (Matrix.of (fun i => (fun j => ∑ a : Fin k, z i ^ a.val * t (a,j)) ᵥ* P i)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [B, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.vecMul_apply, dotProduct, Matrix.col_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
  have bn : B.det ≠ 0 := by
    obtain ⟨t,ht⟩ := interpolate z hz P hp 1
    intro h
    have e := eval t
    simp only [ht,h,map_zero] at e
    change (0 : K) = (1 : Matrix (Fin k) (Fin k) K).det at e
    exact zero_ne_one (e.trans det_one)
  by_contra! fail
  apply bn
  apply MvPolynomial.funext_set (fun _ => S) (fun _ => hs)
  intro t ht
  rw [eval, map_zero]
  exact fail t (fun a => ht a (Set.mem_univ _))

/-- The determinant criterion yields an actual cyclic row for the
semilinear operator v ↦ σ(v)D. -/
theorem cyclic (σ : K ≃+* K) (fixed : {x | σ x = x}.Infinite)
    (D : Matrix (Fin k) (Fin k) K) (hd : D.det ≠ 0)
    (Z : K) (hz : Function.Injective (fun i : Fin k => σ^[i.val] Z)) :
    ∃ r : ℕ → Fin k → K, (∀ i, r (i+1) = (σ ∘ r i) ᵥ* D) ∧
      (Matrix.of (fun i : Fin k => r i.val)).det ≠ 0 := by
  let P : ℕ → Matrix (Fin k) (Fin k) K :=
    Nat.rec 1 (fun _ a => (σ.toRingHom.mapMatrix a)*D)
  have hp (i : ℕ) : (P i).det ≠ 0 := by
    induction i with
    | zero => exact (by simp [P])
    | succ i ih =>
      change (σ.toRingHom.mapMatrix (P i) * D).det ≠ 0
      rw [det_mul, ← RingHom.map_det]
      exact mul_ne_zero ((map_ne_zero_iff _ σ.injective).mpr ih) hd
  obtain ⟨t,ht,hn⟩ := constants _ hz (fun i => P i.val) (fun i => hp i.val) _ fixed
  let v : ℕ → Fin k → K := fun i j => ∑ a : Fin k, (σ^[i] Z) ^ a.val * t (a,j)
  have ht' (a) : σ (t a) = t a := ht a
  have hv (i : ℕ) : σ ∘ v i = v (i+1) := by
    funext j
    simp only [v, Function.comp_apply, map_sum, map_mul, map_pow,
      Function.iterate_succ_apply', ht']
  refine ⟨fun i => v i ᵥ* P i, ?_, hn⟩
  intro i
  have he : σ ∘ (v i ᵥ* P i) = (σ ∘ v i) ᵥ* (σ.toRingHom.mapMatrix (P i)) := by
    funext j
    exact σ.toRingHom.map_vecMul (P i) (v i) j
  dsimp only
  rw [he,hv,vecMul_vecMul]

/-- The last row is a combination of the original basis with a nonzero
initial coefficient. The witness against a zero coefficient is a column
that separates the final row from the other shifted rows. -/
theorem row_recurrence (σ : K ≃+* K) (D : Matrix (Fin k) (Fin k) K)
    (hd : D.det ≠ 0) (r : ℕ → Fin k → K) (step : ∀ i, r (i+1) = (σ ∘ r i) ᵥ* D)
    (hk : 0 < k) (hr : (Matrix.of (fun i : Fin k => r i.val)).det ≠ 0) :
    ∃ b : Fin k → K, b ⟨0,hk⟩ ≠ 0 ∧
      r k = b ᵥ* Matrix.of (fun i : Fin k => r i.val) := by
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun i => r i.val
  let B := σ.toRingHom.mapMatrix A * D
  have hb : B.det ≠ 0 := by
    unfold B
    rw [det_mul, ← RingHom.map_det]
    exact mul_ne_zero ((map_ne_zero_iff _ σ.injective).mpr hr) hd
  let b := r k ᵥ* A⁻¹
  have h : r k = b ᵥ* A := by
    dsimp only [b]
    rw [vecMul_vecMul, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hr),vecMul_one]
  refine ⟨b,?_,h⟩
  intro hz
  let w : Fin k → K := fun i => if i.val+1 = k then 1 else 0
  let x := B⁻¹ *ᵥ w
  have hx : B *ᵥ x = w := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hb), one_mulVec]
  have ht (i : Fin k) : r (i.val+1) ⬝ᵥ x = w i := by
    rw [step]
    exact congrFun hx i
  have key : r k ⬝ᵥ x = 1 := by
    have := ht ⟨k-1,by omega⟩
    simpa [w,Nat.sub_add_cancel hk] using this
  have zero : r k ⬝ᵥ x = 0 := by
    rw [h, ← dotProduct_mulVec, dotProduct]
    refine sum_eq_zero fun i _ => ?_
    by_cases h0 : i.val = 0
    · rw [show i = ⟨0,hk⟩ from Fin.ext h0, hz, zero_mul]
    · have hi : i.val-1+1 = i.val := by omega
      have h2 : r i.val ⬝ᵥ x = 0 := by
        have hw := ht ⟨i.val-1,by omega⟩
        simpa [w,hi,i.isLt.ne] using hw
      exact mul_eq_zero_of_right _ h2
  exact zero_ne_one (zero.symm.trans key)

/-- Scalar solutions with a nonzero first value give vector solutions. -/
theorem from_scalar (σ : K ≃+* K) (D : Matrix (Fin k) (Fin k) K)
    (r : ℕ → Fin k → K) (step : ∀ i, r (i+1) = (σ ∘ r i) ᵥ* D)
    (hk : 0 < k) (hr : (Matrix.of (fun i : Fin k => r i.val)).det ≠ 0)
    (b : Fin k → K) (recurrence : r k = b ᵥ* Matrix.of (fun i : Fin k => r i.val))
    (f c : K) (hf : f ≠ 0) (hc : σ c = c)
    (scalar : c^k * σ^[k] f = ∑ i : Fin k, b i * (c^i.val * σ^[i.val] f)) :
    ∃ y : Fin k → K, y ≠ 0 ∧ D *ᵥ y = c • (σ ∘ y) := by
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun i => r i.val
  let w : ℕ → K := fun i => c^i * σ^[i] f
  let y := A⁻¹ *ᵥ (fun i : Fin k => w i.val)
  have hy : A *ᵥ y = (fun i : Fin k => w i.val) := by
    dsimp only [y]
    rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hr),one_mulVec]
  have value (j : ℕ) (hj : j ≤ k) : r j ⬝ᵥ y = w j := by
    rcases hj.eq_or_lt with rfl | hj
    · rw [recurrence, ← dotProduct_mulVec]
      change b ⬝ᵥ A *ᵥ y = w _
      rw [hy]
      exact scalar.symm
    · exact congrFun hy ⟨j,hj⟩
  refine ⟨y,?_,?_⟩
  · intro h0
    have h := value 0 hk.le
    rw [h0,dotProduct_zero] at h
    exact hf (by simpa [w] using h.symm)
  have hs : (σ.toRingHom.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ σ.injective).mpr hr
  apply mulVec_injective_of_det_ne_zero hs
  funext i
  change ((σ ∘ r i.val) ⬝ᵥ D *ᵥ y) = (σ ∘ r i.val) ⬝ᵥ c • (σ ∘ y)
  rw [dotProduct_mulVec, ← step, value _ i.isLt, dotProduct_smul]
  have e : (σ ∘ r i.val) ⬝ᵥ (σ ∘ y) = σ (r i.val ⬝ᵥ y) :=
    (σ.toRingHom.map_dotProduct (r i.val) y).symm
  rw [e,value _ i.isLt.le]
  simp only [w, smul_eq_mul, Function.iterate_succ_apply', map_mul, map_pow, hc, pow_succ]
  ring

end Rows


section Lattice
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : V →ₗ[ℚ] V) (w : V →+ ℝ) {q : ℝ}

theorem dilation (scale : ∀ v, w (A v) = q * w v) (i : ℕ) (x : V) :
    w ((A^i) x) = q^i * w x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ']
    change w (A ((A^i) x)) = _
    rw [scale,ih,mul_assoc]

/-- Realize a prescribed change of exponents in the rational vector space. -/
theorem lift_shift [FiniteDimensional ℚ V] (scale : ∀ v, w (A v) = q * w v)
    (sep : Function.Injective w) (hq : 1 < q) {i : ℕ} (hi : i ≠ 0) (u : V) :
    ∃ r, (A^i) r - r = u := by
  have H : Function.Injective (⇑(A^i - (1 : V →ₗ[ℚ] V))) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    change (A^i) x - x = 0 at hx
    apply sep
    have hw := congrArg w (sub_eq_zero.mp hx)
    rw [dilation A w scale] at hw
    have hp := one_lt_pow₀ hq hi
    rw [map_zero]
    exact (mul_eq_zero.mp (show (q^i-1)*w x = 0 by linarith)).resolve_left (by linarith)
  exact (LinearMap.injective_iff_surjective.mp H) u

/-- A lowest-weight tie always exists, and is a tie of the actual exponents. -/
theorem initial_face [FiniteDimensional ℚ V] (scale : ∀ v, w (A v) = q * w v)
    (sep : Function.Injective w) (hq : 1 < q) (s : Finset ℕ) (hs : s.Nonempty)
    (positive : ∀ i ∈ s, i ≠ 0) (u : ℕ → V) :
    ∃ r : V, (∀ i ∈ s, w (u 0 + r) ≤ w (u i + (A^i) r)) ∧
      ∃ i ∈ s, u 0 + r = u i + (A^i) r := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image s
      (fun j => (w (u 0) - w (u j))/(q^j-1)) hs
  obtain ⟨r,hr⟩ := lift_shift A w scale sep hq (positive i hi) (u 0-u i)
  have tie : u 0 + r = u i + (A^i) r := by rw [sub_eq_iff_eq_add.mp hr]; abel
  have val : (w (u 0) - w (u i))/(q^i-1) = w r := by
    have e := congrArg w hr
    rw [map_sub, map_sub, dilation A w scale] at e
    rw [div_eq_iff (ne_of_gt (sub_pos.mpr (one_lt_pow₀ hq (positive i hi))))]
    linarith
  refine ⟨r,?_,i,hi,tie⟩
  intro j hj
  have le := hmax j hj
  rw [val,div_le_iff₀ (sub_pos.mpr (one_lt_pow₀ hq (positive j hj)))] at le
  rw [map_add, map_add, dilation A w scale]
  linarith
end Lattice

section Root
open Polynomial
/-- Distinct tied indices with nonzero coefficients and a nonzero
constant coefficient yield a nonzero root in the coefficient field. -/
theorem indicial {K : Type*} [Field K] [IsAlgClosed K] (s : Finset ℕ)
    (c : ℕ → K) (h0 : 0 ∈ s) (hc : c 0 ≠ 0)
    (ht : ∃ i ∈ s, i ≠ 0 ∧ c i ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∑ i ∈ s, c i*b^i = 0 := by
  let p : K[X] := ∑ i ∈ s, C (c i) * X^i
  have coeff_p (j : ℕ) (hj : j ∈ s) : p.coeff j = c j := by
    simp [p,hj]
  obtain ⟨i,hi,hi0,hci⟩ := ht
  have hp : p.degree ≠ 0 := by
    intro h
    exact hci ((coeff_p i hi).symm.trans
      (coeff_eq_zero_of_degree_lt (by rw [h]; exact_mod_cast Nat.pos_of_ne_zero hi0)))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root p hp
  change eval b p = 0 at hb
  refine ⟨b,?_,?_⟩
  · intro eq
    rw [eq,← coeff_zero_eq_eval_zero,coeff_p 0 h0] at hb
    exact hc hb
  · simpa [p, eval_finsetSum] using hb
end Root


section Contraction
variable {V K : Type*}

/-- Agreement below a cutoff. -/
def agrees (w : V → ℝ) (p : ℝ) (f g : V → K) :=
  ∀ v, w v < p → f v = g v

/-- A positive initial gap and the coefficient propagation estimate
give an actual fixed point. The predicate on supports can encode
both the common lattice and the bound on the size of exponents. -/
theorem series_limit [Zero K] (w : V → ℝ) (T : (V → K) → V → K)
    (allowed : V → Prop) {q a : ℝ} (hq : 1 < q) (ha : 0 < a)
    (gap : agrees w a 0 (T 0))
    (contract : ∀ p > 0, ∀ f g, agrees w p f g → agrees w (q*p) (T f) (T g))
    (preserve : ∀ f, (∀ v, f v ≠ 0 → allowed v) → ∀ v, T f v ≠ 0 → allowed v) :
    ∃ F, T F = F ∧ agrees w a 0 F ∧ (∀ v, F v ≠ 0 → allowed v) ∧
         ∀ n : ℕ, agrees w (q^n*a) (T^[n] 0) F := by
  have qp : 0 < q := by linarith
  have pair (n : ℕ) : agrees w (q^n*a) (T^[n] 0) (T^[n+1] 0) := by
    induction n with
    | zero => simpa using gap
    | succ n ih =>
      have h := contract (q^n*a) (by positivity) _ _ ih
      rw [Function.iterate_succ_apply' T (n+1), Function.iterate_succ_apply' T n,
        pow_succ', mul_assoc]
      rw [Function.iterate_succ_apply' T n] at h
      exact h
  have between (i j : ℕ) (h : i ≤ j) :
      agrees w (q^i*a) (T^[i] 0) (T^[j] 0) := by
    induction j, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih =>
      intro v hv
      have lt : w v < q^j*a := lt_of_lt_of_le hv
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hij) ha.le)
      exact (ih v hv).trans (pair j v lt)
  have ex (v : V) : ∃ n : ℕ, w v < q^n*a := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w v/a) hq
    exact ⟨n,(div_lt_iff₀ ha).mp hn⟩
  choose idx hi using ex
  let F : V → K := fun v => (T^[idx v] 0) v
  have limit (n : ℕ) : agrees w (q^n*a) (T^[n] 0) F := by
    intro v hv
    rcases le_total n (idx v) with h | h
    · exact between n _ h v hv
    · exact (between _ n h v (hi v)).symm
  refine ⟨F,?_,by simpa using limit 0,?_,limit⟩
  · funext v
    let n := idx v
    have h' : w v < q^(n+1)*a := lt_of_lt_of_le (hi v)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le (Nat.le_succ n)) ha.le)
    have hv := limit (n+1) v h'
    rw [Function.iterate_succ_apply'] at hv
    rw [pow_succ', mul_assoc] at h'
    exact (contract _ (by positivity) _ _ (limit n) v h').symm.trans hv
  · have each (n : ℕ) : ∀ v, T^[n] 0 v ≠ 0 → allowed v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact preserve _ ih
    exact fun v => each (idx v) v

theorem unique_series (w : V → ℝ) (T : (V → K) → V → K)
    {q a : ℝ} (hq : 1 < q) (ha : 0 < a)
    (contract : ∀ p > 0, ∀ f g, agrees w p f g → agrees w (q*p) (T f) (T g))
    (f g : V → K) (hf : T f = f) (hg : T g = g) (gap : agrees w a f g) :
    f = g := by
  have qp : 0 < q := by linarith
  have step (n : ℕ) : agrees w (q^n*a) f g := by
    induction n with
    | zero => simpa using gap
    | succ n ih =>
      have h := contract _ (by positivity) _ _ ih
      rw [hf,hg,← mul_assoc,← pow_succ'] at h
      exact h
  funext v
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w v/a) hq
  exact step n v ((div_lt_iff₀ ha).mp hn)

/-- In any finite coefficient calculation, the input to a propagated
term has weight multiplied by at least q. Extra exponents from the
multiplying series can only raise that weight. -/
theorem propagate {ι : Type*} [AddCommMonoid K] [Mul K]
    (w : V → ℝ) {q p : ℝ} (hq : 0 < q)
    (s : V → Finset ι) (pick : V → ι → V) (scale : V → ι → K) (base f g : V → K)
    (hb : ∀ v, ∀ i ∈ s v, q*w (pick v i) ≤ w v) (h : agrees w p f g) :
    agrees w (q*p) (fun v => base v + ∑ i ∈ s v, scale v i * f (pick v i))
      (fun v => base v + ∑ i ∈ s v, scale v i * g (pick v i)) := by
  intro v hv
  apply congrArg (base v + ·)
  refine sum_congr rfl ?_
  intro i hi
  rw [h _ (lt_of_mul_lt_mul_left ((hb v i hi).trans_lt hv) hq.le)]
end Contraction


section Cone
variable {V : Type*} [NormedAddCommGroup V]

/-- Finite sums of propagated generators retain the original linear
bound, with one fixed loss independent of the propagation depths. -/
theorem cone {ι : Type*} (s : Finset ι) (u v : ι → V)
    (n : ι → ℕ) (w : V →+ ℝ) {q C D : ℝ} (hq : 0 < q) (hd : 0 ≤ D)
    (slow : ∀ j ∈ s, ‖u j‖ ≤ C*w (u j))
    (power : ∀ j ∈ s, ‖v j‖ ≤ D * q^(n j) * ‖u j‖)
    (weight : ∀ j ∈ s, w (v j) = q^(n j)*w (u j)) :
    ‖∑ i ∈ s, v i‖ ≤ (D*C)*w (∑ i ∈ s, v i) := by
  rw [map_sum, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ D * q^(n i) * ‖u i‖ := power i hi
    _ ≤ D * q^(n i) * (C*w (u i)) :=
      mul_le_mul_of_nonneg_left (slow i hi) (by positivity)
    _ = _ := by rw [weight i hi]; ring

/-- A linear relative error bound on a tail preserves positive weight. -/
theorem positive_tail {t T u v a C : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (h1 : |u-T*t| ≤ v*a) (h2 : a ≤ C*t) (h3 : v*C < T) : 0 < u := by
  nlinarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left h2 hv]

end Cone


section Assemble
variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- The series-theoretic input to the finite-dimensional reduction. -/
def scalar_solutions : Prop :=
  ∀ k : ℕ, ∀ hk : 0 < k, ∀ b : Fin k → K, b ⟨0,hk⟩ ≠ 0 →
    ∃ f c : K, f ≠ 0 ∧ c ≠ 0 ∧ σ c = c ∧
      c^k * σ^[k] f = ∑ i : Fin k, b i * (c^i.val * σ^[i.val] f)

/-- Reduction from a matrix of any positive size to the scalar input. -/
theorem eigenvector (fixed : {x | σ x = x}.Infinite)
    (Z : K) (hz : Function.Injective fun i : ℕ => σ^[i] Z)
    (solve : scalar_solutions σ) {k : ℕ} (hk : 0 < k)
    (D : Matrix (Fin k) (Fin k) K) (hd : D.det ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ σ c = c ∧
      ∃ y : Fin k → K, y ≠ 0 ∧ D *ᵥ y = c • (σ ∘ y) := by
  obtain ⟨r,step,hr⟩ := cyclic σ fixed D hd Z (hz.comp Fin.val_injective)
  obtain ⟨b,hb,recurs⟩ := row_recurrence σ D hd r step hk hr
  obtain ⟨f,c,hf,hc,hs,scalar⟩ := solve k hk b hb
  exact ⟨c,hc,hs,from_scalar σ D r step hk hr b recurs f c hf hs scalar⟩

theorem complete_column [CharZero K] {α : Type*} [Fintype α] [DecidableEq α]
    (first : α) (y : α → K) (hy : y ≠ 0) :
    ∃ H : Matrix α α K, H.det ≠ 0 ∧ H.col first = y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  let B : Matrix α α K := (1 : Matrix α α K).updateCol j y
  have dh : B.det ≠ 0 := by
    have a := det_updateCol_sum (1 : Matrix α α K) j y
    have he : (fun k => ∑ i, y i • (1 : Matrix α α K) k i) = y := by
      funext i
      simp [Matrix.one_apply]
    rw [he,det_one, smul_eq_mul,mul_one] at a
    exact a ▸ hj
  refine ⟨B.submatrix id (Equiv.swap first j),?_,?_⟩
  · rw [det_permute']
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) dh
  · funext i
    simp [B]

/-- Send the chosen eigenvector to the first coordinate. -/
theorem split_off [CharZero K] {α : Type*} [Fintype α] [DecidableEq α]
    (first : α) (D : Matrix α α K) (hd : D.det ≠ 0)
    (c : K) (y : α → K) (hy : y ≠ 0) (he : D *ᵥ y = c • (σ ∘ y)) :
    ∃ H B : Matrix α α K, H.det ≠ 0 ∧ B.det ≠ 0 ∧
      D * H = σ.toRingHom.mapMatrix H * B ∧ B.col first = c • Pi.single first 1 := by
  obtain ⟨H,hH,col⟩ := complete_column first y hy
  let P := σ.toRingHom.mapMatrix H
  have hp : P.det ≠ 0 := by
    unfold P
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ σ.injective).mpr hH
  let B := P⁻¹*(D*H)
  have hb : D * H = P * B := by
    unfold B
    rw [← mul_assoc, mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp),one_mul]
  refine ⟨H,B,hH,?_,hb,?_⟩
  · intro h
    have eq := congrArg Matrix.det hb
    rw [det_mul,det_mul,h,mul_zero] at eq
    exact mul_ne_zero hd hH eq
  · apply mulVec_injective_of_det_ne_zero hp
    rw [← mulVec_single_one, mulVec_mulVec, ← hb, ← mulVec_mulVec, mulVec_single_one,
        col, he, mulVec_smul,mulVec_single_one]
    rw [← col]
    rfl

set_option maxHeartbeats 1600000 in
/-- Conditional triangularization theorem. Once the scalar equation
has a nontrivial solution for every finite recurrence with nonzero
initial and final coefficients, the full matrix conclusion follows. -/
theorem triangularize [CharZero K] (fixed : {x | σ x = x}.Infinite)
    (Z : K) (hz : Function.Injective fun i : ℕ => σ^[i] Z)
    (solve : scalar_solutions σ) (k : ℕ)
    (D : Matrix (Fin k) (Fin k) K) (hd : D.det ≠ 0) :
    ∃ H B : Matrix (Fin k) (Fin k) K, H.det ≠ 0 ∧
      D * H = σ.toRingHom.mapMatrix H * B ∧
      (∀ i, B i i ≠ 0 ∧ σ (B i i) = B i i) ∧
      ∀ i j, j < i → B i j = 0 := by
  induction k with
  | zero =>
    exact ⟨1,1,by simp,Subsingleton.elim _ _,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨c,hc,hσ,y,hy,he⟩ := eigenvector σ fixed Z hz solve (Nat.succ_pos _) D hd
    let e : (Fin 1 ⊕ Fin k) ≃ Fin (k+1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
    obtain ⟨H,B,hH,hB,eq,col⟩ := split_off σ (e (.inl 0)) D hd c y hy he
    let A := B.submatrix e e
    let C : Matrix (Fin 1) (Fin 1) K := Matrix.of (fun _ _ => c)
    have hc₁ : A.toBlocks₁₁ = C := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change B.col (e (.inl 0)) (e (.inl 0)) = c
      rw [col]
      simp
    have hc₂ : A.toBlocks₂₁ = 0 := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change B.col (e (.inl 0)) (e (.inr i)) = 0
      rw [col]
      simp
    have block : A = fromBlocks C A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
      rw [← hc₁, ← hc₂, fromBlocks_toBlocks]
    have inv : A.toBlocks₂₂.det ≠ 0 := by
      have h : A.det ≠ 0 := by
        dsimp only [A]
        rw [det_submatrix_equiv_self]
        exact hB
      rw [block,det_fromBlocks_zero₂₁] at h
      exact (mul_ne_zero_iff.mp h).2
    obtain ⟨U,T,hu,hut,td,tri⟩ := ih A.toBlocks₂₂ inv
    let Q := fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 U
    let R := fromBlocks C (A.toBlocks₁₂ * U) 0 T
    have key : A * Q = Q.map σ * R := by
      dsimp only [Q,R]
      conv_lhs => lhs; rw [block]
      rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.map_zero _ (map_zero σ),
        hut, RingHom.mapMatrix_apply]
    let V := Q.submatrix e.symm e.symm
    let W := R.submatrix e.symm e.symm
    have bw : B * V = V.map σ * W := by
      have h := congrArg (fun X : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) K =>
        X.submatrix e.symm e.symm) key
      rw [← submatrix_mul_equiv A Q e.symm e.symm e.symm,
          ← submatrix_mul_equiv _ R e.symm e.symm e.symm] at h
      have ea : A.submatrix e.symm e.symm = B := by ext i j; simp [A]
      rw [ea] at h
      exact h
    refine ⟨H*V,W,?_,?_,?_,?_⟩
    · rw [det_mul]
      refine mul_ne_zero hH ?_
      dsimp only [V,Q]
      rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul]
      exact hu
    · rw [← mul_assoc, eq, mul_assoc, bw, map_mul, mul_assoc]
      rfl
    · intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      cases i with
      | inl i => simpa [W,R,C] using And.intro hc hσ
      | inr i => simpa [W,R] using td i
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      have val₁ (a : Fin 1) : (e (.inl a)).val = 0 := by
        have : a = 0 := Subsingleton.elim _ _
        subst a
        rfl
      have val₂ (a : Fin k) : (e (.inr a)).val = 1+a.val := rfl
      intro lt
      change (e j).val < (e i).val at lt
      cases i <;> cases j <;> simp only [val₁,val₂] at lt
      · omega
      · omega
      · simp [W,R]
      · rename_i i j
        simpa [W,R] using tri i j (by omega)
theorem fixed_infinite [CharZero K] : {x | σ x = x}.Infinite := by
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
  rintro _ ⟨i,rfl⟩
  exact map_natCast σ i

/-- A monomial with positive weight has an infinite orbit. -/
theorem orbit (ord : K → ℝ) (Z : K) {q : ℝ} (hp : 0 < ord Z)
    (hq : 1 < q) (scale : ∀ x, x ≠ 0 → ord (σ x) = q * ord x)
    (hne : Z ≠ 0) :
    Function.Injective fun i : ℕ => σ^[i] Z := by
  have nz (i : ℕ) : σ^[i] Z ≠ 0 := by
    induction i with
    | zero => exact hne
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (map_ne_zero_iff σ σ.injective).mpr ih
  have weight (i : ℕ) : ord (σ^[i] Z) = q^i * ord Z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',scale _ (nz i),ih,pow_succ',mul_assoc]
  have mono : StrictMono fun i : ℕ => ord (σ^[i] Z) := by
    intro i j lt
    simp only [weight]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hq lt) hp
  exact fun _ _ he => mono.injective (congrArg ord he)
end Assemble

#print axioms interpolate
#print axioms constants
#print axioms cyclic
#print axioms row_recurrence
#print axioms from_scalar
#print axioms dilation
#print axioms lift_shift
#print axioms initial_face
#print axioms indicial
#print axioms series_limit
#print axioms unique_series
#print axioms propagate
#print axioms cone
#print axioms positive_tail
#print axioms eigenvector
#print axioms complete_column
#print axioms split_off
#print axioms triangularize
#print axioms fixed_infinite
#print axioms orbit
end LatticeTriangular
