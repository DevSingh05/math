import Mathlib.Tactic

/-! Finite estimates in "All prime steps after revealing the periodic structure".
The inputs to the entropy estimates include the already bounded covariance
and the conditional scalar comparison. -/

namespace PrimeBand
open Finset Real

section Rounding
variable {I : Type*} [Fintype I]

theorem mix_square (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    (∑ i, w i * x i)^2 ≤ ∑ i, w i * (x i)^2 := by
  let u := ∑ i, w i * x i
  have s : (∑ i, (2*u)*(w i*x i) - (∑ i, u^2*w i)) ≤
      ∑ i, w i*(x i)^2 := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [mul_nonneg (hw i) (sq_nonneg (x i-u))]
  simp only [← mul_sum,h,mul_one] at s
  unfold u at s
  linarith

theorem cutoff {p d C c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hp : 1/2 ≤ p) (hd : d ≤ c/(8*m)) (he : C ≤ c/(8*m)) :
    (2*d+2*C)/p ≤ c/m := by
  apply (div_le_iff₀ (by linarith : 0 < p)).mpr
  field_simp at hd he ⊢
  nlinarith

theorem exponential_split {a b c : ℝ} (hc : 0 ≤ c) :
    exp (c*(a+b)^2/4) ≤ (exp (c*a^2)+exp (c*b^2))/2 := by
  apply le_trans (b := exp (c*a^2/2+c*b^2/2))
  · apply exp_le_exp.mpr
    nlinarith [mul_nonneg hc (sq_nonneg (a-b))]
  rw [Real.exp_add]
  have e (w : ℝ) : exp (w/2)^2 = exp w := by
    rw [sq,←Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (exp (c*a^2/2)-exp (c*b^2/2)),e (c*a^2),e (c*b^2)]

theorem moment_op (p x : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i) :
    c * (∑ i, p i * x i^2) + ∑ i, p i ≤ ∑ i, p i * exp (c*x i^2) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (c*x i^2)) (hp i)]

theorem rational_perturbation (p q z : I → ℝ) {M ε : ℝ} (hm : 0 ≤ M)
    (h : ∀ i, |z i| ≤ M) (hd : (∑ i, |p i-q i|) ≤ ε) :
    (∑ i, p i*z i) ≤ (∑ i, q i*z i) + ε*M := by
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hm)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

end Rounding

theorem cell_disjoint {q R a b i j : ℕ} (hq : 0 < q)
    (hi : i < R) (hj : j < R)
    (hs : a/q % R = b/q % R) (he : a+q*i = b+q*j) : i=j ∧ a=b := by
  have hd := congrArg (· / q) he
  simp only [Nat.add_mul_div_left _ _ hq] at hd
  have h : i ≡ j [MOD R] := by
    apply Nat.ModEq.add_left_cancel' (b/q)
    have e : a/q ≡ b/q [MOD R] := hs
    exact (e.add_right i).symm.trans (hd ▸ Nat.ModEq.refl _)
  have e := h.eq_of_lt_of_lt hi hj
  exact ⟨e,by subst j; omega⟩

theorem small_cross {q R n : ℝ} (hn : 0 < n) (hr : 0 ≤ R)
    {e : ℝ} (budget : q*R ≤ e*n) :
    q*R^2/n ≤ R*e := by
  apply (div_le_iff₀ hn).mpr
  nlinarith [mul_le_mul_of_nonneg_right budget hr]

theorem prime_overlap (S : Finset ℕ) {Q k b : ℕ}
    (hq : 1 < Q) (hk : 0 < k) (hsize : k ≤ Q^b)
    (hp : ∀ p ∈ S, p.Prime ∧ Q ≤ p) :
    (S.filter fun p => p ∣ k).card ≤ b := by
  let D := S.filter fun p => p ∣ k
  have hsub : D ⊆ k.primeFactors := by
    intro p h
    obtain ⟨hs,hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hp p hs).1,hd,hk.ne'⟩
  have hpow : Q^D.card ≤ k := by
    calc
      _ = ∏ _p ∈ D, Q := by simp
      _ ≤ ∏ p ∈ D, p := by
        apply Finset.prod_le_prod (by intros;omega)
        exact fun p h => (hp p (mem_filter.mp h).1).2
      _ ≤ k := Nat.le_of_dvd hk
        ((prod_dvd_prod_of_subset D _ id hsub).trans (Nat.prod_primeFactors_dvd k))
  by_contra! h
  exact (pow_lt_pow_right₀ hq h).not_ge (hpow.trans hsize)

theorem band_bound (S : Finset ℕ) {Q n b : ℕ} (hq : 1 < Q)
    (hsize : n ≤ Q^b) (hp : ∀ p ∈ S, p.Prime ∧ Q ≤ p)
    (Φ Δ : ℕ → ℝ) (hn : ∀ i, 0 ≤ Φ i)
    (h : ∀ p ∈ S, Δ p ≤ 2*∑ k ∈ Icc 1 n, if p ∣ k then Φ k else 0) :
    ∑ p ∈ S, Δ p ≤ 2*b*∑ k ∈ Icc 1 n, Φ k := by
  apply le_trans (sum_le_sum h)
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rw [←sum_filter, sum_const, nsmul_eq_mul]
  have e := prime_overlap S hq h1 (h2.trans hsize) hp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (hn i)

#print axioms mix_square
#print axioms cutoff
#print axioms exponential_split
#print axioms moment_op
#print axioms rational_perturbation
#print axioms cell_disjoint
#print axioms small_cross
#print axioms prime_overlap
#print axioms band_bound
/-- If two descendants come from different copies of the same
position in a repeated string, the displacement is within one
child length of a nonzero multiple of the repeat length. -/
theorem collision {n L i j a b : ℕ} (ha : a < n) (hb : b < n)
    (hle : i < j) (h : i % L = j % L) :
    ∃ u : ℕ, 1 ≤ u ∧
      (j*n+b)-(i*n+a) < u*(L*n)+n ∧
      u*(L*n) < (j*n+b)-(i*n+a)+n := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hle.le).mp h
  have hp : 0 < u := by
    by_contra! he
    have : u = 0 := by omega
    rw [this,mul_zero] at hu
    omega
  have e : j*n=i*n+u*(L*n) := by
    rw [show j=i+u*L by rw [mul_comm u L, ← hu]; omega]
    ring
  exact ⟨u,hp,by rw [e];omega,by rw [e];omega⟩

open scoped Classical in
noncomputable def bad (N n L : ℕ) : Finset ℕ := (Icc 1 N).filter fun k =>
  ∃ u : ℕ, 1 ≤ u ∧ k < u*(L*n)+n ∧ u*(L*n) < k+n

theorem collision_count (N n L : ℕ) (hn : 0 < n) (hl : 2 ≤ L) :
    (bad N n L).card * L ≤ 4*N := by
  classical
  let P := L*n
  let s := Icc 1 (2*N/P)
  let f := fun u : ℕ => Ico (u*P-n) (u*P+n)
  have hp : 0 < P := by unfold P; positivity
  have hs : bad N n L ⊆ s.biUnion f := by
    intro k hk
    unfold bad at hk
    obtain ⟨hg,u,hu,h1,h2⟩ := mem_filter.mp hk
    obtain ⟨_,hnk⟩ := mem_Icc.mp hg
    have h3 : 2*n ≤ u*P :=
      le_trans (Nat.mul_le_mul_right n hl) (by simpa using Nat.mul_le_mul_right P hu)
    change k < u*P+n at h1
    change u*P < k+n at h2
    refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨hu,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,
      mem_Ico.mpr ⟨?_,h1⟩⟩ <;> omega
  have hcount : (bad N n L).card ≤ (2*N/P)*(2*n) := by
    apply le_trans ((card_le_card hs).trans card_biUnion_le)
    have e : ∑ i ∈ s, (f i).card ≤ ∑ _i ∈ s, 2*n := by
      apply sum_le_sum
      intro i _
      unfold f
      rw [Nat.card_Ico]
      omega
    simpa [s,sum_const,smul_eq_mul,Nat.card_Icc] using e
  refine le_trans (Nat.mul_le_mul_right L hcount) ?_
  rw [show 2*N/P*(2*n)*L=2*(2*N/P*P) by unfold P;ring]
  have := Nat.div_mul_le_self (2*N) P
  omega

theorem phase_average {I J : Type*} [Fintype I] [Fintype J]
    (weights : I → ℝ) (x : I → J → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ weights i) (hs : ∑ i, weights i = 1)
    (h : ∀ i, ∑ j, x i j ^ 2 ≤ C) :
    ∑ j, (∑ i, weights i*x i j)^2 ≤ C := by
  calc
    _ ≤ ∑ j, ∑ i, weights i * x i j ^2 :=
      sum_le_sum (fun j _ => mix_square weights (fun i => x i j) hp hs)
    _ ≤ C := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      calc
        _ ≤ ∑ i, weights i*C := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
        _ = _ := by rw [←sum_mul, hs, one_mul]

theorem lower_half {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    {C : ℝ}
    (h : 2 * (∑ k ∈ Ico 1 N, (1-(k:ℝ)/N)*f k) ≤ C) :
    ∑ k ∈ Icc 1 (N/2), f k ≤ C := by
  apply le_trans _ h
  rw [mul_sum]
  have hr : (0:ℝ) < N := by positivity
  have su : Icc 1 (N/2) ⊆ Ico 1 N := by
    intro k hk
    rw [mem_Icc] at hk
    rw [mem_Ico]
    omega
  refine le_trans (b := ∑ k ∈ Icc 1 (N/2), 2*((1-(k:ℝ)/N)*f k)) ?_
    (sum_le_sum_of_subset_of_nonneg su ?_)
  · apply sum_le_sum
    intro k hk
    rw [mem_Icc] at hk
    have hh : (k:ℝ)/N ≤ 1/2 := by
      apply (div_le_iff₀ hr).mpr
      have : 2*(k:ℝ) ≤ N := by exact_mod_cast (show 2*k ≤ N by omega)
      linarith
    nlinarith [hf k]
  · intro k hk _
    have e : (k:ℝ)/N ≤ 1 :=
      (div_le_one hr).mpr (by exact_mod_cast (mem_Ico.mp hk).2.le)
    exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr e) (hf _))

theorem net_exponent {k d a : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (ha : 2+log 5 ≤ a) :
    exp d * (exp (k*log 5) * exp (-a*(k+d))) ≤ exp (-d) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply exp_le_exp.mpr
  have e : 0 ≤ log 5 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg hd e]

#print axioms collision
#print axioms collision_count
#print axioms phase_average
#print axioms lower_half
#print axioms net_exponent


theorem opposite_pair (v : ℕ → ℤ) (n d r : ℕ) (hd : d ∣ n) :
    (∑ j ∈ range n, if j % d = r then v j else 0) +
    (∑ j ∈ range n, if (n+j) % d = r then -v j else 0) = 0 := by
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  obtain ⟨k,hk⟩ := hd
  rw [hk, Nat.add_comm (d*k), Nat.add_mul_mod_self_left]
  split_ifs <;> simp

#print axioms opposite_pair
end PrimeBand
