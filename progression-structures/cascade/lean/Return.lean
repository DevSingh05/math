import Mathlib.Tactic

/-! Pull divisibility back around a finite ring without a bound on the
first return. The time after which divisibility holds can depend on k. -/
namespace FilterReturn
open Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem tail_kernel (T : V ≃ₗ[K] V) (f : V →ₗ[K] K)
    (t : ℕ → V) (step : ∀ i, t (i+1) = T (t i))
    (N : ℕ) (h : ∀ i ≥ N, f (t i) = 0) : f (t 0) = 0 := by
  let S := {v : V | ∃ i ≥ N, t i = v}
  let W := span K S
  have hi : W.map T.toLinearMap ≤ W := by
    unfold W
    rw [map_span]
    apply span_mono
    rintro _ ⟨_, ⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i+1, by omega, step i⟩
  have he : W.map T.toLinearMap = W :=
    eq_of_le_of_finrank_eq hi (T.finrank_map_eq W)
  have prev : ∀ i, t (i+1) ∈ W → t i ∈ W := by
    intro i hi'
    rw [← he] at hi'
    obtain ⟨v,hv,e⟩ := mem_map.mp hi'
    rw [step] at e
    rwa [← T.injective e]
  have inside : ∀ i, t i ∈ W → t 0 ∈ W := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih => exact fun hw => ih (prev i hw)
  have hw : W ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  exact hw (inside N (subset_span (show t N ∈ S from ⟨N,le_rfl,rfl⟩)))

theorem hits (T : V ≃ₗ[K] V) (f : V →ₗ[K] K) (t : ℕ → V)
    (step : ∀ i, t (i+1) = T (t i)) {s : ℕ} (hs : f (t s) ≠ 0)
    (P N : ℕ) (hp : 0 < P) : ∃ j, N ≤ s+P*j ∧ f (t (s+P*j)) ≠ 0 := by
  have step' (a b : ℕ) : t (a+b) = (T^b) (t a) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc,step,ih,pow_succ']
      rfl
  by_contra! h
  apply hs
  have z := tail_kernel (T^P) f (fun i => t (s+P*i))
    (fun i => by rw [Nat.mul_succ, ← Nat.add_assoc, step' (s+P*i) P]) N
    (fun i hi => h i (by have := Nat.mul_le_mul_right i hp; omega))
  simpa using z

variable {ι : Type*} [Fintype ι]
def total (a : ι → ℕ) (c : ι → ℤ) (n : ℕ) : ℤ :=
  ∑ i, c i * (a i : ℤ)^n

theorem common_period (a : ι → ℕ) (ha : ∀ i, Odd (a i)) (c : ι → ℤ) (k : ℕ) :
    ∃ P > 0, ∀ s j, (total a c (s+P*j) : ZMod (2^k)) = (total a c s : ZMod (2^k)) := by
  let P := Fintype.card (ZMod (2^k))ˣ
  refine ⟨P,Fintype.card_pos,fun s j => ?_⟩
  simp only [total,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro i _
  let y := ZMod.unitOfCoprime (a i) ((ha i).coprime_two_right.pow_right k)
  have hy : (a i : ZMod (2^k))^P = 1 := by
    change (↑y : ZMod (2^k))^P = 1
    rw [← Units.val_pow_eq_pow_val, show y^P = 1 from pow_card_eq_one]
    rfl
  rw [pow_add,pow_mul,hy,one_pow,mul_one]

theorem no_active (T : V ≃ₗ[K] V) (f : V →ₗ[K] K)
    (t : ℕ → V) (step : ∀ i, t (i+1) = T (t i))
    (a : ι → ℕ) (ha : ∀ i, Odd (a i)) (c : ι → ℤ)
    (hnz : ∃ N, ∀ i ≥ N, total a c i ≠ 0)
    (test : ∀ k : ℕ, ∃ N, ∀ i ≥ N, f (t i) ≠ 0 → (2:ℤ)^k ∣ total a c i) :
    ∀ i, f (t i) = 0 := by
  obtain ⟨N,hN⟩ := hnz
  intro i
  by_contra hi
  obtain ⟨j,hj,hv⟩ := hits T f t step hi 1 N (by decide)
  let s := i + 1*j
  let k := (total a c s).natAbs
  obtain ⟨P,hP,per⟩ := common_period a ha c k
  obtain ⟨M,hM⟩ := test k
  obtain ⟨r,hr,hw⟩ := hits T f t step hv P M hP
  have dz : ((2^k : ℕ) : ℤ) ∣ total a c (s+P*r) := by
    push_cast
    exact hM _ hr hw
  have dy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dz
  rw [per s r] at dy
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp dy
  have e := Int.natAbs_le_of_dvd_ne_zero d (hN s hj)
  exact (Nat.lt_two_pow_self (n := k)).not_ge (by simpa using e)

#print axioms tail_kernel
#print axioms hits
#print axioms common_period
#print axioms no_active
end FilterReturn
