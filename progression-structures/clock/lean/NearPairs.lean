import Mathlib.Tactic

/-! Counting pairs of sites in a common low tile when many prime
steps are tested at the same origin. The offset can be arbitrary. -/
namespace NearPairs
open Finset

def near (p q m l : ℕ) := (range l ×ˢ range l).filter fun x =>
  x.1*p ≤ x.2*q + m ∧ x.2*q ≤ x.1*p + m

def same (p q m l h base : ℕ) := (range l ×ˢ range l).filter fun x =>
  (base + h*(x.1*p))/m = (base + h*(x.2*q))/m

theorem close {h m base a b : ℕ} (hh : 0 < h) (hm : 0 < m)
    (e : (base+h*a)/m = (base+h*b)/m) : a ≤ b+m := by
  have h1 := Nat.mod_add_div (base+h*a) m
  rw [e] at h1
  have h2 := Nat.mod_add_div (base+h*b) m
  have h3 := Nat.mod_lt (base+h*a) hm
  have h4 : m ≤ h*m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ h from hh)
  have h5 : h*a ≤ h*(b+m) := by rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left h5 hh

theorem same_near {p q m l h base : ℕ} (hh : 0 < h) (hm : 0 < m) :
    same p q m l h base ⊆ near p q m l := by
  intro x hx
  obtain ⟨h0,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h0,close hh hm e,close hh hm e.symm⟩

theorem recover {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (e : a*p + d*q = c*p + b*q) (eq : a/q = c/q) : a = c ∧ b = d := by
  have he : a*p ≡ c*p [MOD q] := by
    have hh : a*p + d*q ≡ c*p + b*q [MOD q] := by rw [e]
    simpa [Nat.ModEq] using hh
  have cp := (Nat.coprime_primes hq hp).mpr (Ne.symm hne)
  have r : a%q = c%q := Nat.ModEq.cancel_right_of_coprime cp he
  have ha : a=c := by
    calc
      a = a%q+q*(a/q) := (Nat.mod_add_div _ _).symm
      _ = c%q+q*(c/q) := by rw [eq,r]
      _ = c := Nat.mod_add_div _ _
  subst c
  exact ⟨rfl,Nat.mul_right_cancel hq.pos (Nat.add_left_cancel e.symm)⟩

theorem count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (m l : ℕ) : (near p q m l).card ≤ (2*m+1)*(l/q+1) := by
  let target := range (2*m+1) ×ˢ range (l/q+1)
  have ht : target.card = (2*m+1)*(l/q+1) := by simp [target]
  rw [←ht]
  apply card_le_card_of_injOn (fun x => (x.1*p+m-x.2*q,x.1/q))
  · intro x hx
    obtain ⟨h0,hl,hr⟩ := mem_filter.mp hx
    have hu : x.1/q ≤ l/q := Nat.div_le_div_right (mem_range.mp (mem_product.mp h0).1).le
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (Nat.lt_succ_of_le hu)⟩
  · intro x hx y hy hxy
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    have e1 : x.1*p+m-x.2*q = y.1*p+m-y.2*q := congrArg Prod.fst hxy
    have e2 : x.1/q = y.1/q := congrArg Prod.snd hxy
    have h0 : x.1*p + y.2*q = y.1*p + x.2*q := by omega
    exact Prod.ext (recover hp hq hne h0 e2).1 (recover hp hq hne h0 e2).2

theorem distinct_count {p q h m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hh : 0 < h) (hm : 0 < m) (l base : ℕ) :
    (same p q m l h base).card ≤ (2*m+1)*(l/q+1) :=
  (card_le_card (same_near hh hm)).trans (count hp hq hne m l)

theorem diagonal {p m h : ℕ} (hm : 0 < m) (hh : 0 < h) (hp : m < p)
    (l base : ℕ) : (same p p m l h base).card ≤ l := by
  refine le_trans (card_le_card (same_near hh hm)) ?_
  refine le_trans (b := (range l).card) ?_ (card_range _).le
  have eq (x : ℕ × ℕ) (hx : x ∈ near p p m l) : x.1=x.2 := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
    by_contra e
    rcases lt_or_gt_of_ne e with h1|h1
    · have ht := Nat.mul_le_mul_right p (show x.1+1 ≤ x.2 by omega)
      rw [Nat.add_mul,one_mul] at ht
      omega
    · have ht := Nat.mul_le_mul_right p (show x.2+1 ≤ x.1 by omega)
      rw [Nat.add_mul,one_mul] at ht
      omega
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  · exact fun x hx y hy e => Prod.ext e ((eq x hx).symm.trans (e.trans (eq y hy)))

#print axioms close
#print axioms same_near
#print axioms recover
#print axioms count
#print axioms distinct_count
#print axioms diagonal
end NearPairs

namespace NearPairs
open Finset

/-- Uniform version for primes at least Q and l at least Q. -/
theorem cross {p q h m l Q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hh : 0 < h) (hm : 0 < m) (_hQ : 0 < Q) (hq' : Q ≤ q) (hl : Q ≤ l) (base : ℕ) :
    (same p q m l h base).card * Q ≤ 6*m*l := by
  calc
    _ ≤ (2*m+1)*(l/q+1)*Q := Nat.mul_le_mul_right Q (distinct_count hp hq hne hh hm l base)
    _ = (2*m+1)*(l/q*Q+Q) := by ring
    _ ≤ (3*m)*(2*l) := by
      apply Nat.mul_le_mul
      · omega
      · have e := (Nat.mul_le_mul_left (l/q) hq').trans (Nat.div_mul_le_self l q)
        omega
    _ = _ := by ring

noncomputable def block (p m l h base t : ℕ) : ℝ :=
  ∑ i ∈ range l, if (base + h*(i*p))/m = t then (1:ℝ) else 0

theorem overlap_eq (p q m l h base : ℕ) (I : Finset ℕ)
    (cover : ∀ i < l, (base + h*(i*p))/m ∈ I) :
    (∑ t ∈ I, block p m l h base t * block q m l h base t) =
      ((same p q m l h base).card : ℝ) := by
  unfold block
  have e (a b : ℕ) (ha : a ∈ I) :
      (∑ t ∈ I, (if a = t then (1:ℝ) else 0) * (if b = t then 1 else 0)) =
        if a = b then 1 else 0 := by
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,if_pos ha]
    by_cases hba : b = a
    · rw [if_pos hba,if_pos hba.symm]
    · rw [if_neg hba,if_neg (Ne.symm hba)]
  simp only [sum_mul_sum]
  rw [sum_comm]
  unfold same
  rw [← sum_boole,Finset.sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => e _ _ (cover i (mem_range.mp hi))

theorem expand (S I : Finset ℕ) (a : ℕ → ℝ) (m l h base : ℕ)
    (cover : ∀ p ∈ S, ∀ i < l, (base + h*(i*p))/m ∈ I) :
    (∑ t ∈ I, (∑ p ∈ S, |a p| * block p m l h base t)^2) =
       ∑ p ∈ S, ∑ q ∈ S, |a p| * |a q| * (same p q m l h base).card := by
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [←overlap_eq _ _ _ _ _ _ I (cover p hp),mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem norm_bound (S I : Finset ℕ) (a : ℕ → ℝ)
    {h m l Q : ℕ} (hh : 0 < h) (hm : 0 < m) (hmq : m < Q) (hl : Q ≤ l)
    (primes : ∀ p ∈ S, p.Prime) (sizes : ∀ p ∈ S, Q ≤ p) (base : ℕ)
    (cover : ∀ p ∈ S, ∀ i < l, (base + h*(i*p))/m ∈ I) :
    (∑ t ∈ I, (∑ p ∈ S, |a p| * block p m l h base t)^2) ≤
      ((l : ℝ) + 6*m*l/Q*S.card) * ∑ p ∈ S, a p ^ 2 := by
  have hq : 0 < Q := by omega
  have hqr : 0 < (Q:ℝ) := by exact_mod_cast hq
  let D : ℝ := 6*m*l/Q
  have hd : 0 ≤ D := by unfold D; positivity
  rw [expand _ _ _ _ _ _ _ cover]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
           ((if p=q then (l:ℝ)*a q^2 else 0) + D*(|a p| * |a q|)) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hqq => ?_
      by_cases he : p = q
      · subst q
        have e : ((same p p m l h base).card:ℝ) ≤ l := by
          exact_mod_cast diagonal hm hh (hmq.trans_le (sizes p hp)) l base
        rw [if_pos rfl,←sq,sq_abs]
        nlinarith [mul_nonneg hd (mul_self_nonneg |a p|)]
      · have e : ((same p q m l h base).card : ℝ) ≤ D := by
          apply (le_div_iff₀ hqr).mpr
          exact_mod_cast cross (primes p hp) (primes q hqq) he hh hm hq (sizes q hqq) hl base
        rw [if_neg he,zero_add,mul_comm D]
        exact mul_le_mul_of_nonneg_left e (by positivity)
    _ = (l:ℝ)*(∑ p ∈ S, a p ^ 2) + D * (∑ p ∈ S, |a p|)^2 := by
      rw [sq (∑ p ∈ S, |a p|),sum_mul_sum]
      simp only [sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun p hp => by simp [hp]
    _ ≤ _ := by
      have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |a i|)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at he
      rw [add_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hd)

#print axioms cross
#print axioms overlap_eq
#print axioms expand
#print axioms norm_bound
end NearPairs

namespace NearPairs
open Finset

/-- A near-zero signed mean and a lower absolute mean give positive
mass in both directions. Apply this lemma to each signed orientation. -/
theorem good_count (S : Finset ℕ) (z : ℕ → ℝ)
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C) (hn : 0 < (S.card:ℝ))
    (habs : α*S.card ≤ ∑ i ∈ S, |z i|)
    (hmean : -(α*S.card/2) ≤ ∑ i ∈ S, z i)
    (hvar : ∑ i ∈ S, (z i)^2 ≤ C*S.card) :
    α^2*S.card/(64*C) ≤ ((S.filter fun i => α/8 < z i).card:ℝ) := by
  let A := S.filter fun i => α/8 < z i
  have points : (∑ i ∈ S, (|z i| + z i)) ≤
      ∑ i ∈ S, (α/4 + if α/8 < z i then 2*z i else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with e
    · rw [abs_of_pos (by linarith : 0 < z i)]
      linarith
    · rcases le_total 0 (z i) with hi|hi
      · rw [abs_of_nonneg hi]
        linarith
      · rw [abs_of_nonpos hi]
        linarith
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,←mul_sum] at points
  have hs : α*S.card/8 ≤ ∑ i ∈ A, z i := by
    unfold A
    linarith
  have hc := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have var' : (∑ i ∈ A, (z i)^2) ≤ C*S.card := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sq_nonneg (z i))).trans hvar
  have e : (α*S.card/8)^2 ≤ A.card*(C*S.card) :=
    (pow_le_pow_left₀ (by positivity) hs 2).trans
      (hc.trans (mul_le_mul_of_nonneg_left var' (by positivity)))
  apply (div_le_iff₀ (by positivity : 0 < 64*C)).mpr
  apply le_of_mul_le_mul_right _ hn
  change α^2 * S.card * S.card ≤ A.card * (64*C)* S.card
  linarith only [e]

#print axioms good_count
end NearPairs

namespace NearPairs
open Finset

/-- Here t is the square root of the fourth moment cap M. -/
theorem tangent (z : ℝ) {t : ℝ} (ht : 0 < t) :
    12*t^2*z^2 ≤ z^4 + 16*t^3*|z| := by
  have h : 0 ≤ |z| * (|z|-2*t)^2 * (|z|+4*t) := by positivity
  have e : |z| * (|z|-2*t)^2 * (|z|+4*t) =
       |z|^4 + 16*t^3*|z| - 12*t^2*|z|^2 := by ring
  rw [e,show (4:ℕ) = 2*2 by decide,pow_mul |z| 2 2,sq_abs] at h
  linarith only [h]

theorem lower_first (S : Finset ℕ) (z : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hl : S.card / (4:ℝ) ≤ ∑ i ∈ S, z i^2)
    (hu : ∑ i ∈ S, z i^4 ≤ t^2*S.card) :
    (1/(8*t))*S.card ≤ ∑ i ∈ S, |z i| := by
  have e := sum_le_sum (s := S) (fun i _ => tangent (z i) ht)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at e
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*t^2 by positivity)
  linarith only [hu,e,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem upper_second (S : Finset ℕ) (z : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) (hu : ∑ i ∈ S, z i^4 ≤ t^2*S.card) :
    ∑ i ∈ S, z i^2 ≤ t*S.card := by
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => z i ^ 2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←pow_mul] at he
  have he' : (∑ i ∈ S, z i^2)^2 ≤ (t*S.card)^2 := by
    exact he.trans ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq (by ring))
  exact le_of_sq_le_sq he' (by positivity)

theorem moment_count (S : Finset ℕ) (z : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) (hn : 0 < (S.card:ℝ))
    (hl : S.card / (4:ℝ) ≤ ∑ i ∈ S, z i^2)
    (hu : ∑ i ∈ S, z i^4 ≤ t^2*S.card)
    (hm : -((1/(8*t))*S.card/2) ≤ ∑ i ∈ S, z i) :
    (1/(8*t))^2*S.card/(64*t) ≤ ((S.filter fun i => (1/(8*t))/8 < z i).card:ℝ) :=
  good_count S z (by positivity) ht hn (lower_first S z ht hl hu) hm (upper_second S z ht hu)

#print axioms tangent
#print axioms lower_first
#print axioms upper_second
#print axioms moment_count
end NearPairs
