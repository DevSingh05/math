import OMAStatements.S_oeis_a276465

/-! A necessary last-column condition for Krizek's decimal divisor sum.
The clearing-denominators lemmas below are from Left to Solve reduction R2,
https://github.com/lefttosolve2/open-math-agents/pull/144181. -/
namespace DecimalDivisorColumn
open OMA.S_oeis_a276465
lemma width_mono {d n : ℕ} (h : d ≤ n) : (Nat.digits 10 d).length ≤ (Nat.digits 10 n).length :=
  Nat.le_length_digits_le 10 d n h

lemma split_pow {h L : ℕ} (hh : h ≤ L) : (10:ℕ)^L = 10^(L-h)*10^h := by
  rw [← pow_add, Nat.sub_add_cancel hh]

lemma weight_lt {d L : ℕ} (h : (Nat.digits 10 d).length ≤ L) : (d * 10^(L - (Nat.digits 10 d).length)) < 10^L := by
  rw [split_pow h,mul_comm (10^(L-(Nat.digits 10 d).length))]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) (by positivity)

lemma total_eq (n : ℕ) : ((∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) : ℚ) = S n * 10^(Nat.digits 10 n).length := by
  unfold S
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := width_mono (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
  have hpow : (10:ℚ)^(Nat.digits 10 n).length = 10^((Nat.digits 10 n).length-(Nat.digits 10 d).length)*10^(Nat.digits 10 d).length := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  simp only [frac]
  change _ = (d:ℚ)/10^(Nat.digits 10 d).length * 10^(Nat.digits 10 n).length
  rw [hpow]
  field_simp

lemma integral_iff (n : ℕ) : (∃ z : ℤ, S n = z) ↔ 10^(Nat.digits 10 n).length ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) := by
  have he := total_eq n
  constructor
  · rintro ⟨z,hz⟩
    have hnon : 0 ≤ z := by
      have hS : 0 ≤ S n := by unfold S; apply Finset.sum_nonneg; intro d hd; unfold frac; positivity
      rw [hz] at hS
      exact_mod_cast hS
    refine ⟨z.toNat,?_⟩
    rw [hz,mul_comm] at he
    have hz' : (z:ℚ) = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hnon).symm
    rw [hz'] at he
    exact_mod_cast he
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz] at he
    push_cast at he
    change S n = (z:ℚ)
    apply (mul_right_cancel₀ (show (10:ℚ)^(Nat.digits 10 n).length ≠ 0 by positivity))
    simpa only [mul_comm] using he.symm



lemma digit_gap {d n H : ℕ} (hd : 0<d) (hs : 10^H*d ≤ n) :
    (Nat.digits 10 d).length + H ≤ (Nat.digits 10 n).length := by
  have hpos : 0 < (Nat.digits 10 d).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr (by simpa using (show 1≤d by omega))
  obtain ⟨k,hk⟩ : ∃ k, (Nat.digits 10 d).length = k+1 :=
    ⟨(Nat.digits 10 d).length-1,by omega⟩
  have lo : 10^k ≤ d := (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (by omega)
  have lo' : 10^(H+k) ≤ n := by rw [pow_add]; exact (Nat.mul_le_mul_left _ lo).trans hs
  have hh := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lo'
  omega


theorem small_complement_columns {n h r : ℕ} (hn : 0<n) (hr : r ∣ 10)
    (hlen : h ≤ (Nat.digits 10 n).length) (hi : ∃ z : ℤ, S n = z) :
    r^h ∣ ∑ j ∈ n.divisors.filter (· < 10^h),
      (n/j) * 10^((Nat.digits 10 n).length - (Nat.digits 10 (n/j)).length) := by
  let weight := fun d : ℕ => d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)
  have hmod : r^h ∣ 10^h := pow_dvd_pow_of_dvd hr h
  have hall : r^h ∣ ∑ j ∈ n.divisors, weight (n/j) := by
    rw [Nat.sum_div_divisors]
    exact hmod.trans ((pow_dvd_pow 10 hlen).trans ((integral_iff n).mp hi))
  have rest : r^h ∣ ∑ j ∈ n.divisors.filter (fun j => ¬ j < 10^h), weight (n/j) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hd,hbig⟩ := Finset.mem_filter.mp hj
    have hdv := Nat.dvd_of_mem_divisors hd
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hdv) (Nat.pos_of_mem_divisors hd)
    have hsmall : 10^h*(n/j) ≤ n := by
      calc
        10^h * (n/j) ≤ j*(n/j) := Nat.mul_le_mul_right _ (by omega)
        _ = n := Nat.mul_div_cancel' hdv
    have hgap := digit_gap hpos hsmall
    exact hmod.trans (dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega)) _)
  change r^h ∣ ∑ j ∈ n.divisors.filter (· < 10^h), weight (n/j)
  apply (Nat.dvd_add_iff_left rest).mpr
  simpa only [Finset.sum_filter_add_sum_filter_not] using hall

#print axioms small_complement_columns

private def top (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun j => (Nat.digits 10 (n/j)).length = (Nat.digits 10 n).length

private lemma column {n : ℕ} (hn : 0 < n) (hi : ∃ z : ℤ, S n = z) :
    10 ∣ ∑ j ∈ top n, n / j := by
  let L := (Nat.digits 10 n).length
  let weight := fun d : ℕ => d * 10^(L-(Nat.digits 10 d).length)
  have hL : 0 < L := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hw : 10 ∣ ∑ j ∈ n.divisors, weight (n/j) := by
    rw [Nat.sum_div_divisors]
    exact (dvd_pow_self 10 (by omega : L ≠ 0)).trans ((integral_iff n).mp hi)
  have split := Finset.sum_filter_add_sum_filter_not n.divisors
    (fun j => (Nat.digits 10 (n/j)).length = L) (fun j => weight (n/j))
  have other : 10 ∣ ∑ j ∈ n.divisors.filter (fun j => (Nat.digits 10 (n/j)).length ≠ L), weight (n/j) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨_,hne⟩ := Finset.mem_filter.mp hj
    have hle := width_mono (Nat.div_le_self n j)
    exact dvd_mul_of_dvd_right (dvd_pow_self 10 (by dsimp [L] at hne ⊢; omega)) _
  have htop := (Nat.dvd_add_iff_left other).mpr (split ▸ hw)
  convert htop using 1
  apply Finset.sum_congr rfl
  intro j hj
  have heq := (Finset.mem_filter.mp hj).2
  simp [weight, L, heq]

private lemma small {j n : ℕ} (hn : 0<n) (hj : j ∈ top n) : j < 10 := by
  obtain ⟨hd,he⟩ := Finset.mem_filter.mp hj
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hprod := Nat.div_mul_cancel hdiv
  have hpos : 0<n/j := Nat.div_pos (Nat.le_of_dvd hn hdiv) (Nat.pos_of_mem_divisors hd)
  have h₁ := Nat.base_pow_length_digits_le 10 (n/j) (by decide) hpos.ne'
  rw [he] at h₁
  have h₂ := Nat.lt_base_pow_length_digits (m:=n) (by decide : 1 < 10)
  by_contra! bad
  have := Nat.mul_le_mul_left (n/j) bad
  nlinarith

theorem coprime_top_column {n : ℕ} (hn : 0<n) (hc : n.Coprime 10)
    (hi : ∃ z : ℤ, S n = z) :
    63 ∣ n ∧ (Nat.digits 10 (n/9)).length = (Nat.digits 10 n).length := by
  let T := top n
  have hone : 1 ∈ T := by simp [T, top, hn.ne']
  have allowed : T ⊆ ({1,3,7,9} : Finset ℕ) := by
    intro j hj
    have hlt := small hn hj
    have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hj).1
    have hjc := hc.coprime_dvd_left hd
    interval_cases j <;> norm_num at *
  have hrel : (63:ℕ) * (∑ j ∈ T, n/j) = n*(∑ j ∈ T, 63/j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hj).1
    have hk : j ∣ 63 := by
      have h := allowed hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide
    calc
      63 * (n/j) = (63/j*j)*(n/j) := by rw [Nat.div_mul_cancel hk]
      _ = (n/j*j)*(63/j) := by ring
      _ = n*(63/j) := by rw [Nat.div_mul_cancel hd]
  have hcancel : 10 ∣ ∑ j ∈ T, 63/j := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [← hrel]
    exact dvd_mul_of_dvd_right (column hn hi) _
  have h93 : 9 ∈ T → 3 ∈ T := by
    intro hj
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hj
    have hd9 := Nat.dvd_of_mem_divisors hd
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 3 ∣ 9) hd9,hn.ne'⟩, ?_⟩
    have h₁ := width_mono (Nat.div_le_div_left (by decide : 3 ≤ 9) (by decide : 0 < 3) (a:=n))
    have h₂ := width_mono (Nat.div_le_self n 3)
    omega
  have ht : 7 ∈ T ∧ 9 ∈ T := by
    have he : T = ({1,3,7,9} : Finset ℕ).filter (· ∈ T) := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨allowed h,h⟩, And.right⟩
    rw [he] at hcancel
    clear he
    by_cases h3 : 3 ∈ T <;> by_cases h7 : 7 ∈ T <;> by_cases h9 : 9 ∈ T <;>
      first | exact ⟨h7,h9⟩ | exact False.elim (h3 (h93 h9)) |
        norm_num [Finset.filter_insert, Finset.filter_singleton, hone, h3, h7, h9] at hcancel
  obtain ⟨h7,h9⟩ := ht
  refine ⟨?_, (Finset.mem_filter.mp h9).2⟩
  exact (show Nat.Coprime 7 9 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h7).1)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h9).1)

#print axioms coprime_top_column
end DecimalDivisorColumn
