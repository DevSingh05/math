import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A lower bound for the number of distinct products d i with d in one dyadic
interval and 1 ≤ i ≤ H. The proof counts collisions using the reduced
denominator of d/e with d fixed.
-/
open Finset Real
noncomputable section
namespace ProductShadow

variable {Q H d e b : ℕ} {S : Finset ℕ}

def num (d e : ℕ) := d / d.gcd e

def den (d e : ℕ) := e / d.gcd e

lemma den_pos (d : ℕ) (he : 0 < e) : 0 < den d e :=
  Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right d e)) (Nat.gcd_pos_of_pos_right d he)

lemma num_pos (hd : 0 < d) (e : ℕ) : 0 < num d e :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) (Nat.gcd_pos_of_pos_left e hd)

lemma cross (d e : ℕ) : num d e * e = den d e * d := by
  have h₁ : den d e * d.gcd e = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have h₂ : num d e * d.gcd e = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  calc
    _ = num d e * (den d e * d.gcd e) := by rw [h₁]
    _ = den d e * (num d e * d.gcd e) := by ring
    _ = _ := by rw [h₂]

lemma den_dvd {i : ℕ} (he : 0 < e) (h : e ∣ d*i) : den d e ∣ i := by
  have hg := Nat.gcd_pos_of_pos_right d he
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
  obtain ⟨j, hj⟩ := h
  refine ⟨j,?_⟩
  apply Nat.mul_right_cancel hg
  rw [Nat.mul_right_comm (d / _) i _, Nat.mul_right_comm (e / _) j _,
    Nat.div_mul_cancel (Nat.gcd_dvd_left d e), Nat.div_mul_cancel (Nat.gcd_dvd_right d e),hj]

/-- With d and b fixed, the numerator determines e and lies below 2b. -/
lemma den_count (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (hd : d ∈ S) (b : ℕ) :
    (S.filter fun e => den d e = b).card ≤ 2*b := by
  have hd' := mem_Ico.mp (hS hd)
  have hp := hQ.trans_le hd'.1
  rw [← card_range (2*b)]
  apply card_le_card_of_injOn (num d)
  · intro e he
    obtain ⟨hes,heb⟩ := mem_filter.mp he
    have heQ := (mem_Ico.mp (hS hes)).1
    have he' := hQ.trans_le heQ
    apply mem_range.mpr
    apply (Nat.mul_lt_mul_right he').mp
    rw [cross, ← heb]
    calc
      _ < den d e * (2*e) := Nat.mul_lt_mul_of_pos_left
        (hd'.2.trans_le (Nat.mul_le_mul_left 2 heQ)) (den_pos d he')
      _ = _ := by ring
  · intro e he f hf hef
    have hea := (mem_filter.mp he).2
    have hfa := (mem_filter.mp hf).2
    apply Nat.mul_left_cancel (num_pos hp e)
    calc
      _ = den d e * d := cross _ _
      _ = den d f * d := by rw [hea,hfa]
      _ = _ := by rw [hef,cross]

def encounters (H d e : ℕ) : ℝ := ((Icc 1 H).filter fun i => e ∣ d*i).card

lemma encounters_le (H d : ℕ) (he : 0 < e) :
    encounters H d e ≤ (H:ℝ)/den d e := by
  have hp := den_pos d he
  have hc : ((Icc 1 H).filter fun i => e ∣ d*i).card ≤ (Icc 1 (H/den d e)).card := by
    apply card_le_card_of_injOn (fun i => i / den d e)
    · intro i hi
      obtain ⟨hit,hid⟩ := mem_filter.mp hi
      obtain ⟨hip,hiH⟩ := mem_Icc.mp hit
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hip (den_dvd he hid)) hp,
        Nat.div_le_div_right hiH⟩
    · intro i hi j hj hij
      have h₁ := den_dvd he (mem_filter.mp hi).2
      have h₂ := den_dvd he (mem_filter.mp hj).2
      simpa only [Nat.div_mul_cancel h₁,Nat.div_mul_cancel h₂] using
        congrArg (fun t => t * den d e) hij
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold encounters
  apply (le_div_iff₀ (by positivity : (0:ℝ) < den d e)).mpr
  exact_mod_cast (Nat.mul_le_mul_right (den d e) hc).trans (Nat.div_mul_le_self H (den d e))

lemma small_den (H R : ℕ) (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (hd : d ∈ S) :
    (∑ e ∈ S with den d e ≤ R, encounters H d e) ≤ (R:ℝ)*(2*H) := by
  let E := S.filter fun e => den d e ≤ R
  have hepos (e : ℕ) (he : e ∈ E) : 0 < e :=
    hQ.trans_le (mem_Ico.mp (hS (mem_filter.mp he).1)).1
  have hmap (e : ℕ) (he : e ∈ E) : den d e ∈ Icc 1 R :=
    mem_Icc.mpr ⟨den_pos d (hepos e he),(mem_filter.mp he).2⟩
  change (∑ e ∈ E, encounters H d e) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap (encounters H d)]
  calc
    _ ≤ ∑ _b ∈ Icc 1 R, (2:ℝ)*H := by
      apply sum_le_sum
      intro b hb
      have hp : 0 < (b:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
      have hc : (E.filter fun e => den d e = b).card ≤ 2*b := by
        refine (card_le_card ?_).trans (den_count hQ hS hd b)
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
      calc
        _ ≤ ∑ _e ∈ E with den d _e = b, (H:ℝ)/b := by
          apply sum_le_sum
          intro e he
          obtain ⟨hem,heb⟩ := mem_filter.mp he
          simpa only [heb] using encounters_le H d (hepos e hem)
        _ = (((E.filter fun e => den d e = b).card:ℝ))*((H:ℝ)/b) := by
          rw [sum_const,nsmul_eq_mul]
        _ ≤ (2*(b:ℝ))*((H:ℝ)/b) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = 2*H := by field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

lemma row_bound (H : ℕ) (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (hd : d ∈ S) :
    (∑ e ∈ S, encounters H d e) ≤ 3*H*√(S.card:ℝ) := by
  let r := √(S.card:ℝ)
  let R := ⌊r⌋₊
  have hn := card_pos.mpr (show S.Nonempty from ⟨d,hd⟩)
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r^2 = (S.card:ℝ) := Real.sq_sqrt (by positivity)
  have hR : (R:ℝ) ≤ r := Nat.floor_le hr.le
  have hlarge : (∑ e ∈ S with ¬ den d e ≤ R, encounters H d e) ≤ H*r := by
    calc
      _ ≤ ∑ _e ∈ S with ¬ den d _e ≤ R, (H:ℝ)/r := by
        apply sum_le_sum
        intro e he
        obtain ⟨hes,hden⟩ := mem_filter.mp he
        have he' := hQ.trans_le (mem_Ico.mp (hS hes)).1
        have hden' : R+1 ≤ den d e := Nat.succ_le_of_lt (lt_of_not_ge hden)
        have heR : r < (den d e:ℝ) :=
          (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast hden')
        exact (encounters_le H d he').trans (div_le_div_of_nonneg_left
          (by positivity) hr heR.le)
      _ = (((S.filter fun e => ¬ den d e ≤ R).card:ℝ))*((H:ℝ)/r) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ (S.card:ℝ)*((H:ℝ)/r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ = H*r := by rw [← hr₂]; field_simp
  rw [← sum_filter_add_sum_filter_not S (fun e => den d e ≤ R) (encounters H d)]
  calc
    _ ≤ (R:ℝ)*(2*H)+H*r := add_le_add (small_den H R hQ hS hd) hlarge
    _ ≤ r*(2*H)+H*r := add_le_add (mul_le_mul_of_nonneg_right hR (by positivity)) le_rfl
    _ = 3*H*r := by ring

def pairs (S : Finset ℕ) (H : ℕ) := S ×ˢ Icc 1 H

def value (x : ℕ × ℕ) := x.1 * x.2

def shadow (S : Finset ℕ) (H : ℕ) := (pairs S H).image value

lemma mem_shadow {k : ℕ} :
    k ∈ shadow S H ↔ ∃ d ∈ S, ∃ i : ℕ, 1 ≤ i ∧ i ≤ H ∧ d*i = k := by
  constructor
  · intro hk
    obtain ⟨⟨d,i⟩,hp,hv⟩ := mem_image.mp hk
    obtain ⟨hd,hi⟩ := mem_product.mp hp
    exact ⟨d,hd,i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hv⟩
  · rintro ⟨d,hd,i,hi,hiH,hv⟩
    exact mem_image.mpr ⟨(d,i),mem_product.mpr ⟨hd,mem_Icc.mpr ⟨hi,hiH⟩⟩,hv⟩

def multiplicity (S : Finset ℕ) (H k : ℕ) : ℝ :=
  ((pairs S H).filter fun x => value x = k).card

lemma sum_multiplicity (S : Finset ℕ) (H : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ shadow S H, multiplicity S H k * f k) =
    ∑ x ∈ pairs S H, f (value x) := by
  have hmap (x : ℕ × ℕ) (hx : x ∈ pairs S H) : value x ∈ shadow S H :=
    mem_image_of_mem value hx
  rw [← sum_fiberwise_of_maps_to hmap (fun x => f (value x))]
  apply sum_congr rfl
  intro k hk
  unfold multiplicity
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

lemma total (S : Finset ℕ) (H : ℕ) :
    (∑ k ∈ shadow S H, multiplicity S H k) = (S.card:ℝ)*H := by
  simpa only [mul_one, sum_const, nsmul_eq_mul, pairs, card_product, Nat.card_Icc,
    Nat.add_sub_cancel, Nat.cast_mul] using sum_multiplicity S H (fun _ => 1)

/-- For fixed e and product k, at most one multiplier can represent k. -/
lemma multiplicity_bound (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (H k : ℕ) :
    multiplicity S H k ≤ ∑ e ∈ S, if e ∣ k then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold multiplicity
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_product.mp hm).1, ⟨x.2,he.symm⟩⟩
  · intro x hx y hy hxy
    obtain ⟨hm,hk⟩ := mem_filter.mp hx
    have hp := hQ.trans_le (mem_Ico.mp (hS (mem_product.mp hm).1)).1
    apply Prod.ext hxy
    apply Nat.mul_left_cancel hp
    have hk' := (mem_filter.mp hy).2
    unfold value at hk hk'
    rw [hk,hxy,hk']

lemma energy_bound (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (H : ℕ) :
    (∑ k ∈ shadow S H, (multiplicity S H k)^2) ≤ (S.card:ℝ)*(3*H*√(S.card:ℝ)) := by
  simp_rw [sq]
  rw [sum_multiplicity S H (multiplicity S H), pairs, sum_product]
  calc
    _ ≤ ∑ d ∈ S, 3*(H:ℝ)*√(S.card:ℝ) := by
      apply sum_le_sum
      intro d hd
      calc
        _ ≤ ∑ i ∈ Icc 1 H, ∑ e ∈ S, if e ∣ d*i then (1:ℝ) else 0 := by
          exact sum_le_sum fun i _ => multiplicity_bound hQ hS H (d*i)
        _ = ∑ e ∈ S, encounters H d e := by
          rw [sum_comm]
          simp only [encounters,sum_boole]
        _ ≤ _ := row_bound H hQ hS hd
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- The product set contains at least H sqrt(card S) / 3 distinct integers. -/
theorem shadow_lower (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (H : ℕ) :
    (H:ℝ)*√(S.card:ℝ) ≤ 3*((shadow S H).card:ℝ) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rcases Nat.eq_zero_or_pos S.card with h0 | hn
  · simp [h0]
  have hcs := sum_mul_sq_le_sq_mul_sq (shadow S H) (fun _ => (1:ℝ)) (multiplicity S H)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,total] at hcs
  have henergy := hcs.trans (mul_le_mul_of_nonneg_left (energy_bound hQ hS H)
    (by positivity))
  apply (mul_le_mul_iff_right₀ (show 0 < (S.card:ℝ)*H*√(S.card:ℝ) by positivity)).mp
  calc
    _ = ((S.card:ℝ)*H)^2 := by
      calc
        _ = (S.card:ℝ)*H^2*√(S.card:ℝ)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ _ := henergy
    _ = _ := by ring

/-- Equivalent squared bound in the natural numbers. -/
theorem shadow_squared (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q)) (H : ℕ) :
    H^2*S.card ≤ 9*(shadow S H).card^2 := by
  have h := pow_le_pow_left₀ (by positivity) (shadow_lower hQ hS H) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, show (3:ℝ)^2 = 9 by norm_num] at h
  exact_mod_cast h

end ProductShadow
