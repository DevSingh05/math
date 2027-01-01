import Traces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replacing sample time by a smaller polynomial time scale.
No summability of the physical sample times is assumed. -/
open Filter Finset Topology
noncomputable section
namespace HorizonTrace.Widths

variable {t s : ℕ → ℝ} {D : ℕ} {c η : ℝ}

def width (t : ℕ → ℝ) (c : ℝ) (D : ℕ) (n : ℕ) := c * t n ^ D

theorem positive (ht : ∀ n, 0 < t n) (hc : 0 < c) (n : ℕ) :
    0 < width t c D n := mul_pos hc (pow_pos (ht n) _)

theorem decreases (ht : ∀ n, 0 < t n) (hm : Antitone t) (hc : 0 < c) :
    Antitone (width t c D) := fun _ j hij =>
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht j).le (hm hij) _) hc.le

theorem strict (ht : ∀ n, 0 < t n) (hm : StrictAnti t) (hc : 0 < c) (hd : 0 < D) :
    StrictAnti (width t c D) := fun _ j hij =>
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hm hij) (ht j).le hd.ne') hc

theorem comparison (ht : ∀ n, 0 < t n) (hc : 0 < c)
    {i j : ℕ} {A : ℝ} (h : t j ≤ A * t i) :
    width t c D j ≤ A^D * width t c D i := by
  unfold width
  rw [mul_left_comm (A^D),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht j).le h _) hc.le

/-- A telescoping budget on every tail. -/
theorem total (ht : ∀ n, 0 < t n) (hs : ∀ n, 0 < s n) (he : 0 < η)
    (h : ∀ n, s n ≤ η * (t n - t (n+1))) (N : ℕ) :
    Summable s ∧ (∑' i, s (i+N)) ≤ η*t N := by
  have hb (m : ℕ) : ∑ i ∈ range m, s (i+N) ≤ η*t N := by
    apply (sum_le_sum (s := range m) fun i _ => h (i+N)).trans
    have te := sum_range_sub' (fun i => t (i+N)) m
    simp only [zero_add,Nat.add_right_comm _ 1 N] at te
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ he.le
    exact te.trans_le (sub_le_self _ (ht _).le)
  exact ⟨(summable_nat_add_iff N).mp
    (summable_of_sum_range_le (fun _ => (hs _).le) hb),
    Real.tsum_le_of_sum_range_le (fun _ => (hs _).le) hb⟩

/-- For widths that decrease with index, every column of a triangular
interaction matrix bounded by the source width has this total budget. -/
theorem columns (hs : ∀ n, 0 < s n) (hm : Antitone s) (h : Summable s)
    (i : ℕ) : (i:ℝ) * s i ≤ ∑' k, s k := by
  calc
    _ = ∑ _j ∈ range i, s i := by simp
    _ ≤ ∑ j ∈ range i, s j := sum_le_sum fun j hj => hm (mem_range.mp hj).le
    _ ≤ _ := h.sum_le_tsum _ (fun j _ => (hs j).le)

structure Fits (t s : ℕ → ℝ) (η : ℝ) : Prop where
  pos : ∀ n, 0 < s n
  anti : StrictAnti s
  gap : ∀ n, s n ≤ η * (t n - t (n+1))
  short : ∀ n, s n < η * t n
  summable : Summable s
  tail : ∀ n, (∑' i, s (i+n)) ≤ η * t n

theorem select (ht : ∀ n, 0 < t n) (hm : StrictAnti t) (hc : 0 < c)
    (hd : 0 < D) (hg : ∀ n, c * t n^D ≤ t n - t (n+1)) (he : 0 < η) :
    Fits t (width t (η*c) D) η := by
  have hp := positive (D := D) ht (mul_pos he hc)
  have h (n : ℕ) : width t (η*c) D n ≤ η * (t n - t (n+1)) := by
    rw [width,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg _) he.le
  exact ⟨hp,strict ht hm (mul_pos he hc) hd,h,
    fun n => (h n).trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ (ht _)) he),
    (total ht hp he h 0).1,fun n => (total ht hp he h n).2⟩

theorem select_tail (ht : ∀ n, 0 < t n) (hm : StrictAnti t) (hc : 0 < c)
    (hd : 0 < D) (hg : ∀ᶠ n in atTop, c * t n^D ≤ t n - t (n+1)) (he : 0 < η) :
    ∀ᶠ N in atTop, Fits (fun n => t (n+N)) (fun n => width t (η*c) D (n+N)) η := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop N] with n hn
  apply select (t := fun j => t (j+n)) (fun _ => ht _)
    (fun _ _ hij => hm (Nat.add_lt_add_right hij _)) hc hd _ he
  intro j
  rw [Nat.add_right_comm j 1 n]
  exact hN _ (by omega)


variable {V U : Type*} [NormedAddCommGroup V] [NormedAddCommGroup U]

/-- The target sequence need not be in a sequence space initially. -/
def Rapid (t : ℕ → ℝ) (x : ℕ → V) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C * t n^d

theorem rapid_iff (ht : ∀ n, 0 < t n) (hm : Antitone t) (hc : 0 < c) (hd : 0 < D)
    (x : ℕ → V) : Rapid t x ↔ Rapid (width t c D) x := by
  constructor
  · intro h d
    obtain ⟨C,hC,hx⟩ := h (D*d)
    refine ⟨C/c^d,by positivity,fun n => (hx n).trans_eq ?_⟩
    rw [width,mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hc d).ne',pow_mul]
  · intro h d
    obtain ⟨C,hC,hx⟩ := h d
    have hp := ht 0
    refine ⟨C*c^d*(t 0^((D-1)*d)),by positivity,fun n => (hx n).trans ?_⟩
    rw [width,mul_pow,← pow_mul,show D*d = (D-1)*d+d by
      conv_lhs => rw [show D = D-1+1 by omega, add_mul, one_mul]]
    rw [pow_add,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ht n).le (hm (Nat.zero_le n)) _) (by positivity))
      (pow_pos (ht n) d).le

theorem weighted_rapid (hs : ∀ n, 0 < s n) {x : ℕ → V} {y : ℕ → U}
    (hx : Rapid s x) {B : ℝ} (hB : 0 ≤ B) (e : ℕ)
    (h : ∀ i, ‖y i‖ ≤ B * ‖x i‖ / s i ^ e) : Rapid s y := by
  intro d
  obtain ⟨C,hC,hx'⟩ := hx (d+e)
  refine ⟨B*C,mul_nonneg hB hC,fun i => (h i).trans ?_⟩
  rw [div_le_iff₀ (pow_pos (hs i) _)]
  exact (mul_le_mul_of_nonneg_left (hx' i) hB).trans_eq (by rw [pow_add]; ring)

/-- All orders of polynomial loss are summable in norm. -/
theorem weighted_sum (hs : ∀ n, 0 < s n) (hsum : Summable s)
    {x : ℕ → V} (hx : Rapid s x) (d : ℕ) :
    Summable (fun i => ‖x i‖ / s i ^ d) := by
  obtain ⟨C,_,h⟩ := hx (d+1)
  apply Summable.of_nonneg_of_le _ _ (hsum.mul_left C)
  · intro i
    exact div_nonneg (norm_nonneg _) (pow_pos (hs i) _).le
  · intro i
    apply (div_le_iff₀ (pow_pos (hs i) _)).mpr
    exact (h i).trans_eq (by rw [pow_succ]; ring)

theorem norm_summable (hs : ∀ n, 0 < s n) (hsum : Summable s)
    {x : ℕ → V} (hx : Rapid s x) : Summable (fun i => ‖x i‖) := by
  simpa using weighted_sum hs hsum hx 0

theorem as_record (hs : ∀ n, 0 < s n) (hsum : Summable s)
    {x : ℕ → V} (hx : Rapid s x) :
    ∃ r : Record V, Flat s r ∧ ∀ i, r i = x i := by
  have hn := norm_summable hs hsum hx
  obtain ⟨C,hC,h⟩ := hx 0
  have he : Summable (fun i => ‖x i‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hn.mul_left C)
    intro i
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by simpa using h i) (norm_nonneg _)
  have hm : Memℓp x 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using he
  exact ⟨⟨x,hm⟩,hx,fun _ => rfl⟩

theorem late_budget (hs : ∀ n, 0 < s n) (hsum : Summable s)
    {x : ℕ → V} (hx : Rapid s x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, ∃ y : Record V, Flat (fun i => s (i+N)) y ∧
      (∀ i, y i = x (i+N)) ∧ ‖y‖ < r := by
  have hn := norm_summable hs hsum hx
  filter_upwards [(tendsto_sum_nat_add (fun i => ‖x i‖)).eventually (gt_mem_nhds hr)]
    with N hN
  have ht : Rapid (fun i => s (i+N)) (fun i => x (i+N)) := by
    intro d
    obtain ⟨C,hc,h⟩ := hx d
    exact ⟨C,hc,fun _ => h _⟩
  obtain ⟨y,hy,h⟩ := as_record (fun i => hs (i+N)) ((summable_nat_add_iff N).mpr hsum) ht
  refine ⟨y,hy,h,?_⟩
  exact (norm_le_series y ((summable_nat_add_iff N).mpr hn) (fun i => by rw [h])).trans_lt hN



/-- There is no need to rescale a prescribed signal when the starting
index is allowed to depend on the signal and the desired output radius. -/
theorem every_late_tail (ht : ∀ n, 0 < t n) (hm : StrictAnti t) (hc : 0 < c)
    (hd : 0 < D) (hg : ∀ᶠ n in atTop, c * t n^D ≤ t n - t (n+1)) (he : 0 < η)
    {x : ℕ → V} {y : ℕ → U} (hx : Rapid t x) {B : ℝ} (hB : 0 ≤ B) (e : ℕ)
    (h : ∀ i, ‖y i‖ ≤ B * ‖x i‖ / (width t (η*c) D i) ^ e)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, Fits (fun n => t (n+N)) (fun n => width t (η*c) D (n+N)) η ∧
      ∃ w : Record U, Flat (fun n => width t (η*c) D (n+N)) w ∧
      (∀ i, w i = y (i+N)) ∧ ‖w‖ < r := by
  have H := select_tail ht hm hc hd hg he
  obtain ⟨n,hn⟩ := H.exists
  have hp := positive (D := D) ht (mul_pos he hc)
  have hs := (summable_nat_add_iff n).mp hn.summable
  have hxs := (rapid_iff ht hm.antitone (mul_pos he hc) hd x).mp hx
  exact H.and (late_budget hp hs (weighted_rapid hp hxs hB e h) hr)

/-- A small optical perturbation on the retained tail still misses every
discarded band. Compare the shifted depth at i against the band at j < i.
Here d n is the base optical depth and m is a lower slope in proper time. -/
theorem depth_room (H : Fits t s η) (hm : StrictAnti t) {i j : ℕ} (hij : j < i)
    {m A : ℝ} (hp : 0 < m) (ha : 0 ≤ A) (hη : 2*A*η < m)
    (d : ℕ → ℝ) (hd : m * (t j - t i) ≤ d j - d i)
    {u v : ℝ} (hu : u ≤ d i + A*s i) (hv : d j - A*s j ≤ v) :
    u < v := by
  have hj := H.gap j
  have hsi := H.anti hij
  have hnext := hm.antitone (show j+1 ≤ i from hij)
  have h₁ := mul_le_mul_of_nonneg_left hsi.le ha
  have h₂ := mul_le_mul_of_nonneg_left hj ha
  have h₃ := mul_lt_mul_of_pos_right hη (sub_pos.mpr (hm (Nat.lt_succ_self j)))
  have h₄ := mul_le_mul_of_nonneg_left hnext hp.le
  linarith only [h₁,h₂,h₃,h₄,hd,hu,hv]

/-- The available upper estimate on the optical change may have a high
power of the source width. Every exponent at least one suffices here. -/
theorem absorb {s r C A : ℝ} {e : ℕ} (hs : 0 ≤ s) (hu : s ≤ 1) (he : 1 ≤ e)
    (hp : 0 ≤ C*r) (hb : C*r ≤ A) : C*r*s^e ≤ A*s := by
  have h : s^e ≤ s := by simpa using pow_le_pow_of_le_one hs hu he
  exact (mul_le_mul_of_nonneg_left h hp).trans (mul_le_mul_of_nonneg_right hb hs)

#print axioms positive
#print axioms decreases
#print axioms strict
#print axioms comparison
#print axioms total
#print axioms columns
#print axioms select
#print axioms select_tail
#print axioms rapid_iff
#print axioms weighted_rapid
#print axioms weighted_sum
#print axioms norm_summable
#print axioms as_record
#print axioms late_budget
#print axioms every_late_tail
#print axioms depth_room
#print axioms absorb
end HorizonTrace.Widths
