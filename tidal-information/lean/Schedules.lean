import Inference
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section SchedulesPart

/-!
# Precision thresholds for schedules converging to a single node

The power schedule includes its harmonic boundary. Two schedules for
which all jets are critical are given, with growing precision and with
unit precision.
-/

open Set Filter Topology
noncomputable section
namespace BranchJet

variable {t w : ℕ → ℝ} {a b c p q : ℝ} {h : ℕ}

theorem crit_limit (ht : Tendsto t atTop (𝓝 a)) :
    crit t w a h ↔ ¬ Summable (fun i => |t i-a|^(2*h) * w i) := by
  constructor
  · intro hc
    simpa only [indicator_univ] using hc univ univ_mem
  intro hd U hU hs
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (eventually_mem_set.mpr hU))
  apply hd
  rw [← summable_nat_add_iff n]
  refine ((summable_nat_add_iff n).mpr hs).congr fun i => ?_
  rw [indicator_of_mem (hn (i+n) (Nat.le_add_left n i))]

theorem only_limit (ht : Tendsto t atTop (𝓝 a)) (hc : crit t w b h) : b = a := by
  by_contra hn
  obtain ⟨U,V,hU,hV,hb,ha,hdis⟩ := t2_separation hn
  apply hc U (hU.mem_nhds hb)
  obtain ⟨n,hN⟩ := eventually_atTop.mp (ht.eventually (hV.eventually_mem ha))
  rw [← summable_nat_add_iff n]
  refine summable_zero.congr fun i => ?_
  have hne : t (i+n) ∉ U := fun hi =>
    disjoint_left.mp hdis hi (hN (i+n) (Nat.le_add_left n i))
  rw [indicator_of_notMem hne,zero_mul]

def powerTime (a c p : ℝ) (i : ℕ) : ℝ := a + c * ((i:ℝ) + 1)^(-p)

def powerWeight (q : ℝ) (i : ℕ) : ℝ := ((i:ℝ) + 1)^q

theorem power_pos (q : ℝ) (i : ℕ) : 0 < powerWeight q i :=
  Real.rpow_pos_of_pos (by positivity) _

theorem power_limit (a c : ℝ) (hp : 0 < p) :
    Tendsto (powerTime a c p) atTop (𝓝 a) := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold powerTime
  simpa only [Function.comp_def,mul_zero,add_zero] using
    (((tendsto_rpow_neg_atTop hp).comp ht).const_mul c).const_add a

theorem power_window (a : ℝ) (hc : 0 < c) (hp : 0 < p) (i : ℕ) :
    powerTime a c p i ∈ Icc a (a+c) := by
  have h1 : 1 ≤ (i:ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have he := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hp.le)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hc.le
      (Real.rpow_nonneg (by positivity) _)),
    add_le_add_right (mul_le_of_le_one_right hc.le he) _⟩

theorem power_moment (a p q : ℝ) (hc : 0 < c) (h i : ℕ) :
    |powerTime a c p i - a| ^ (2*h) * powerWeight q i =
      c^(2*h) * ((i:ℝ) + 1)^(q-2*p*h) := by
  have hx : 0 < (i:ℝ) + 1 := by positivity
  have hy := Real.rpow_pos_of_pos hx (-p)
  rw [powerTime,powerWeight,add_sub_cancel_left,abs_of_pos (mul_pos hc hy),mul_pow,
    ← Real.rpow_mul_natCast hx.le, mul_assoc, ← Real.rpow_add hx]
  congr 2
  push_cast
  ring

theorem power_at (a q : ℝ) (hc : 0 < c) (hp : 0 < p) (h : ℕ) :
    crit (powerTime a c p) (powerWeight q) a h ↔ 2*p*h ≤ q+1 := by
  rw [crit_limit (power_limit a c hp)]
  simp_rw [power_moment a p q hc]
  rw [summable_mul_left_iff (pow_ne_zero _ hc.ne')]
  have hs : Summable (fun i : ℕ => ((i:ℝ) + 1)^(q-2*p*h)) ↔ q-2*p*h < -1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      ((summable_nat_add_iff (f := fun i : ℕ => (i:ℝ)^(q-2*p*h)) 1).trans
        Real.summable_nat_rpow)
  rw [hs,not_lt]
  constructor <;> intro h' <;> linarith

theorem power_crit (hc : 0 < c) (hp : 0 < p) (a b q : ℝ) (h : ℕ) :
    crit (powerTime a c p) (powerWeight q) b h ↔ b = a ∧ 2*p*h ≤ q+1 := by
  constructor
  · intro hh
    have he := only_limit (power_limit a c hp) hh
    subst b
    exact ⟨rfl,(power_at a q hc hp h).mp hh⟩
  · rintro ⟨rfl,hh⟩
    exact (power_at _ q hc hp h).mpr hh

#print axioms crit_limit
#print axioms only_limit
#print axioms power_pos
#print axioms power_limit
#print axioms power_window
#print axioms power_moment
#print axioms power_at
#print axioms power_crit

def geoTime (a c : ℝ) (i : ℕ) : ℝ := a + c * (2:ℝ)⁻¹ ^ i

def geoWeight (i : ℕ) : ℝ := 2 ^ (i^2)

theorem geo_pos (i : ℕ) : 0 < geoWeight i := by unfold geoWeight; positivity

theorem geo_limit (a c : ℝ) : Tendsto (geoTime a c) atTop (𝓝 a) := by
  have ht : Tendsto (fun i : ℕ => (2:ℝ)⁻¹ ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold geoTime
  simpa only [mul_zero,add_zero] using (ht.const_mul c).const_add a

theorem geo_window (a : ℝ) (hc : 0 < c) (i : ℕ) :
    geoTime a c i ∈ Icc a (a+c) := by
  have he : (2:ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hc.le (by positivity)),
    add_le_add_right (mul_le_of_le_one_right hc.le he) _⟩

theorem geo_moment (a : ℝ) (hc : 0 < c) {i h : ℕ} (hi : 2*h ≤ i) :
    c^(2*h) ≤ |geoTime a c i - a| ^ (2*h) * geoWeight i := by
  have hl : i * (2*h) ≤ i^2 := by simpa only [sq] using Nat.mul_le_mul_left i hi
  rw [geoTime,geoWeight,add_sub_cancel_left,abs_of_pos (by positivity),mul_pow,
    mul_assoc,← pow_mul,inv_pow]
  apply le_mul_of_one_le_right (by positivity)
  rw [le_inv_mul_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ (by norm_num) hl

theorem geo_crit (hc : 0 < c) (a b : ℝ) (h : ℕ) :
    crit (geoTime a c) geoWeight b h ↔ b = a := by
  refine ⟨only_limit (geo_limit a c),?_⟩
  rintro rfl
  rw [crit_limit (geo_limit _ _)]
  intro hs
  have hle : c^(2*h) ≤ 0 := by
    apply ge_of_tendsto hs.tendsto_atTop_zero
    filter_upwards [eventually_ge_atTop (2*h)] with i hi
    exact geo_moment _ hc hi
  exact (not_le_of_gt (pow_pos hc _)) hle

#print axioms geo_pos
#print axioms geo_limit
#print axioms geo_window
#print axioms geo_moment
#print axioms geo_crit

def logTime (a c : ℝ) (i : ℕ) : ℝ := a + c / Real.log ((i:ℝ)+2)

theorem log_limit (a c : ℝ) : Tendsto (logTime a c) atTop (𝓝 a) := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp ht)
  unfold logTime
  simpa only [Function.comp_def,div_eq_mul_inv,mul_zero,add_zero] using
    (hs.const_mul c).const_add a

theorem log_window (a : ℝ) (hc : 0 < c) (i : ℕ) :
    logTime a c i ∈ Icc a (a+c / Real.log 2) := by
  have hi : 2 ≤ (i:ℝ)+2 := le_add_of_nonneg_left (by positivity)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := Real.log_le_log (by norm_num) hi
  exact ⟨le_add_of_nonneg_right (div_nonneg hc.le (h2.le.trans he)),
    add_le_add_right (div_le_div_of_nonneg_left hc.le h2 he) _⟩

theorem log_moment (a : ℝ) (hc : 0 < c) (h : ℕ) :
    ∀ᶠ i : ℕ in atTop, c^(2*h) * ((i:ℝ)+2) ^ (-1:ℝ) ≤
      |logTime a c i - a| ^ (2*h) * (1:ℝ) := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp := (isLittleO_log_rpow_rpow_atTop (↑(2*h)) (s := 1) zero_lt_one).def zero_lt_one
  filter_upwards [ht.eventually hp] with i hi
  have hb : 1 < (i:ℝ)+2 := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hlog := Real.log_pos hb
  have hx : 0 < (i:ℝ)+2 := zero_lt_one.trans hb
  have hle : (Real.log ((i:ℝ)+2)) ^ (2*h) ≤ (i:ℝ)+2 := by
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one, one_mul,
      abs_of_pos (pow_pos hlog (2*h)),abs_of_pos hx] using hi
  rw [logTime, add_sub_cancel_left,abs_of_pos (div_pos hc hlog), div_pow,mul_one,
    Real.rpow_neg_one,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hlog _) hle) (pow_nonneg hc.le _)

theorem log_crit (hc : 0 < c) (a b : ℝ) (h : ℕ) :
    crit (logTime a c) (fun _ => 1) b h ↔ b = a := by
  refine ⟨only_limit (log_limit a c),?_⟩
  intro heq
  subst b
  rw [crit_limit (log_limit _ _)]
  intro hs
  obtain ⟨n,hn⟩ := eventually_atTop.mp (log_moment a hc h)
  have hsum : Summable (fun i : ℕ => c^(2*h) * ((i:ℝ)+2)^(-1:ℝ)) := by
    rw [← summable_nat_add_iff n]
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun i => hn (i+n) (Nat.le_add_left n i)) ((summable_nat_add_iff n).mpr hs)
  rw [summable_mul_left_iff (pow_ne_zero _ hc.ne')] at hsum
  have hbase : Summable (fun i : ℕ => (i:ℝ)^(-1:ℝ)) := by
    rw [← summable_nat_add_iff 2]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hsum
  exact (lt_irrefl _) (Real.summable_nat_rpow.mp hbase)

#print axioms log_limit
#print axioms log_window
#print axioms log_moment
#print axioms log_crit
end BranchJet

end
end SchedulesPart
