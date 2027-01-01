import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A rapid pattern excluded by every nonzero rescaling

A smooth matrix curve in a common frame has a bounded derivative near
the crossing. The prescribed directions may change with the sample.
Only a lower bound on their norm at spikes and zero at the next sample
are used. The same pattern defeats every derivative bound and every tail.
-/

noncomputable section
open Set Filter Topology
namespace HorizonTrace.PowerGap

def Lower (t : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c*t n^d ≤ t n - t (n+1)

def Rapid (t f : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * t n^d

variable {t : ℕ → ℝ} {i : ℕ → ℕ}

/-- Equivalently one can use a nonnegative power in the relative gap. -/
theorem relative (ht : ∀ n, 0 < t n) : Lower t ↔
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c*t n^d ≤ (t n - t (n+1))/t n := by
  constructor
  · rintro ⟨d,hd,c,hc,N,hN⟩
    refine ⟨d-1,c,hc,N,fun n hn => ?_⟩
    rw [le_div_iff₀ (ht n),mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
    exact hN n hn
  · rintro ⟨d,c,hc,N,hN⟩
    refine ⟨d+1,by omega,c,hc,N,fun n hn => ?_⟩
    rw [pow_succ,← mul_assoc]
    exact (le_div_iff₀ (ht n)).mp (hN n hn)

structure Pairs (t : ℕ → ℝ) (i : ℕ → ℕ) : Prop where
  apart : ∀ k, i k + 2 ≤ i (k+1)
  small : ∀ k, t (i k) ≤ 1/2
  close : ∀ k, t (i k) - t (i k + 1) < (t (i k)^(k+1))^2

theorem extract (ht : Tendsto t atTop (𝓝 0)) (h : ¬ Lower t) : ∃ i, Pairs t i := by
  unfold Lower at h
  push Not at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  have good : ∀ k l : ℕ, ∃ n ≥ l, t n ≤ 1/2 ∧ t n - t (n+1) < (t n^(k+1))^2 := by
    intro k l
    obtain ⟨n,hge,hn⟩ := h ((k+1)*2) (by omega) 1 (by norm_num) (max N l)
    rw [one_mul,pow_mul] at hn
    exact ⟨n,le_of_max_le_right hge,(hN n (le_of_max_le_left hge)).le,hn⟩
  choose pick hge hs hc using good
  let i (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (pick 0 0)
    (fun j n => pick (j+1) (n+2)) k
  refine ⟨i,fun j => hge (j+1) (i j+2),?_,?_⟩
  · rintro (_|j)
    · exact hs 0 0
    · exact hs (j+1) (i j+2)
  · rintro (_|j)
    · exact hc 0 0
    · exact hc (j+1) (i j+2)

theorem Pairs.increasing (H : Pairs t i) : StrictMono i :=
  strictMono_nat_of_lt_succ fun k => by have := H.apart k; omega

theorem Pairs.skip (H : Pairs t i) (k : ℕ) : i k + 1 ∉ range i := by
  rintro ⟨j,hj⟩
  rcases le_or_gt j k with h|h
  · have h₁ := H.increasing.monotone h
    omega
  · have h₁ := H.increasing.monotone (show k+1 ≤ j from h)
    have h₂ := H.apart k
    omega

def spikes (t : ℕ → ℝ) (i : ℕ → ℕ) : ℕ → ℝ :=
  Function.extend i (fun k => t (i k)^(k+1)) 0

theorem Pairs.first (H : Pairs t i) (k : ℕ) : spikes t i (i k) = t (i k)^(k+1) :=
  H.increasing.injective.extend_apply _ _ _

theorem outside {n : ℕ} (hn : n ∉ range i) : spikes t i n = 0 :=
  Function.extend_apply' _ _ _ hn

theorem Pairs.second (H : Pairs t i) (k : ℕ) : spikes t i (i k + 1) = 0 :=
  outside (H.skip k)

theorem Pairs.nonneg (H : Pairs t i) (ht : ∀ n, 0 < t n) (n : ℕ) : 0 ≤ spikes t i n := by
  by_cases hn : n ∈ range i
  · obtain ⟨k,rfl⟩ := hn
    rw [H.first]
    exact (pow_pos (ht _) _).le
  · rw [outside hn]

theorem Pairs.size (H : Pairs t i) (ht : ∀ n, 0 < t n) (k : ℕ) :
    spikes t i (i k) ≤ (1/2:ℝ)^k := by
  rw [H.first]
  apply (pow_le_pow_left₀ (ht _).le (H.small k) _).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem Pairs.rapid (H : Pairs t i) (ht : ∀ n, 0 < t n) (hm : Antitone t) :
    Rapid t (spikes t i) := by
  intro d
  have hp := pow_pos (ht (i d)) d
  have hb : t (i d)^d ≤ 1 := pow_le_one₀ (ht _).le ((H.small d).trans (by norm_num))
  refine ⟨(t (i d)^d)⁻¹,(inv_pos.mpr hp).le,fun n => ?_⟩
  rw [abs_of_nonneg (H.nonneg ht n)]
  by_cases hn : n ∈ range i
  · obtain ⟨k,rfl⟩ := hn
    have hk : t (i k) ≤ 1 := (H.small k).trans (by norm_num)
    rw [H.first]
    rcases le_or_gt d k with h|h
    · apply (pow_le_pow_of_le_one (ht _).le hk (show d ≤ k+1 by omega)).trans
      exact le_mul_of_one_le_left (pow_pos (ht _) _).le ((one_le_inv₀ hp).mpr hb)
    · apply (pow_le_one₀ (ht _).le hk (n := k+1)).trans
      rw [← div_eq_inv_mul]
      exact (one_le_div hp).mpr
        (pow_le_pow_left₀ (ht _).le (hm (H.increasing h).le) _)
  · rw [outside hn]
    exact mul_nonneg (inv_pos.mpr hp).le (pow_pos (ht _) _).le

theorem Pairs.square_sum (H : Pairs t i) (ht : ∀ n, 0 < t n) :
    Summable (fun n => spikes t i n ^ 2) := by
  rw [← H.increasing.injective.summable_iff (fun n hn => by simp [outside hn])]
  apply Summable.of_nonneg_of_le _ _
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · intro k
    exact sq_nonneg _
  · intro k
    change spikes t i (i k) ^ 2 ≤ _
    have h := H.size ht k
    rw [sq]
    exact (mul_le_of_le_one_right (H.nonneg ht _)
      (h.trans (pow_le_one₀ (by norm_num) (by norm_num)))).trans h

/-- For every finite coefficient and every positive rescaling this
same pattern has a strictly excessive adjacent jump arbitrarily late. -/
theorem Pairs.jump (H : Pairs t i) (ht : ∀ n, 0 < t n)
    {B c : ℝ} (hb : 0 < B) (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, 0 < spikes t i n ∧ spikes t i (n+1) = 0 ∧
      B * (t n - t (n+1)) < c * spikes t i n := by
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨k,hk,hu⟩ := ((eventually_ge_atTop N).and
    (hd.eventually (gt_mem_nhds (div_pos hc hb)))).exists
  have hpos : 0 < spikes t i (i k) := by rw [H.first]; exact pow_pos (ht _) _
  refine ⟨i k,hk.trans (H.increasing.id_le k),hpos,H.second k,?_⟩
  have hgap := H.close k
  rw [← H.first k,sq] at hgap
  apply (mul_lt_mul_of_pos_left hgap hb).trans
  rw [← mul_assoc, mul_comm B]
  exact mul_lt_mul_of_pos_right
    ((lt_div_iff₀ hb).mp ((H.size ht k).trans_lt hu)) hpos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Common-frame comparison on a sufficiently short time window.
The bound B may depend on the curve. -/
def Controlled (f : ℝ → E) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ B : ℝ, 0 < B ∧
    ∀ x, 0 < x → x ≤ T → DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ B

/-- If a strongest component of size c*y is fitted, the physical
matrix difference must have at least this norm up to a fixed factor
absorbed in c. A zero record gives the zero matrix. -/
def Fits (t y : ℕ → ℝ) (f : ℝ → E) (c : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, c*y n ≤ ‖f (t n)‖ ∧ (y n = 0 → f (t n) = 0)

theorem Pairs.no_fit (H : Pairs t i) (ht : ∀ n, 0 < t n) (hm : Antitone t)
    (hz : Tendsto t atTop (𝓝 0))
    {f : ℝ → E} (hf : Controlled f) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ¬ Fits t (spikes t i) f c N := by
  intro hfit
  obtain ⟨T,hT,B,hB,hder⟩ := hf
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hT))
  obtain ⟨n,hn,_,hnz,hjump⟩ := H.jump ht hB hc (max N L)
  obtain ⟨hnN,hnL⟩ := max_le_iff.mp hn
  have hji := hm (Nat.le_succ n)
  have hh : ∀ s ∈ Icc (t (n+1)) (t n), DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ B :=
    fun s hs => hder s ((ht _).trans_le hs.1) (hs.2.trans (hL n hnL).le)
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hh s hs).1) (fun s hs => (hh s hs).2) (convex_Icc (t (n+1)) (t n))
    (left_mem_Icc.mpr hji) (right_mem_Icc.mpr hji)
  rw [(hfit (n+1) (by omega)).2 hnz,sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hji)] at hb
  exact hjump.not_ge ((hfit n hnN).1.trans hb)

theorem obstruction (ht : ∀ n, 0 < t n) (hm : Antitone t) (hz : Tendsto t atTop (𝓝 0))
    (h : ¬ Lower t) :
    ∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ Rapid t y ∧ Summable (fun n => y n ^ 2) ∧
      ∀ f : ℝ → E, Controlled f → ∀ c : ℝ, 0 < c → ∀ N, ¬ Fits t y f c N := by
  obtain ⟨i,hi⟩ := extract hz h
  exact ⟨_,hi.nonneg ht,hi.rapid ht hm,hi.square_sum ht,
    fun _ hf _ hc N => hi.no_fit ht hm hz hf hc N⟩

theorem necessary (ht : ∀ n, 0 < t n) (hm : Antitone t) (hz : Tendsto t atTop (𝓝 0))
    (hall : ∀ y : ℕ → ℝ, (∀ n, 0 ≤ y n) → Rapid t y → Summable (fun n => y n ^ 2) →
      ∃ f : ℝ → E, Controlled f ∧ ∃ c : ℝ, 0 < c ∧ ∃ N, Fits t y f c N) :
    Lower t := by
  by_contra h
  obtain ⟨y,hn,hr,hs,hf⟩ := obstruction (E := E) ht hm hz h
  obtain ⟨f,hf',c,hc,N,hN⟩ := hall y hn hr hs
  exact hf f hf' c hc N hN

/-- C¹ near the crossing, with no prescribed common derivative bound,
already suffices to exclude the same spikes. -/
theorem local_control {f : ℝ → E} (hf : ContDiffAt ℝ 1 f 0) : Controlled f := by
  have hd : ContinuousAt (fun x => ‖deriv f x‖) 0 :=
    (hf.derivWithin (m := 0) (by simp)).continuousAt.norm
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), ‖deriv f x‖ < ‖deriv f 0‖ + 1 :=
    hd.eventually (gt_mem_nhds (by simp))
  obtain ⟨u,hu,h⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by simp)).and hg)
  refine ⟨u/2, by positivity, ‖deriv f 0‖+1,by positivity,fun x hx hx' => ?_⟩
  have hx0 : dist x 0 < u := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hx]
    linarith
  exact ⟨(h hx0).1.differentiableAt one_ne_zero, (h hx0).2.le⟩

theorem smooth_exclusion (ht : ∀ n, 0 < t n) (hm : Antitone t)
    (hz : Tendsto t atTop (𝓝 0)) (h : ¬ Lower t) :
    ∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ Rapid t y ∧ Summable (fun n => y n ^ 2) ∧
      ∀ f : ℝ → E, ContDiffAt ℝ 1 f 0 → ∀ c : ℝ, 0 < c → ∀ N, ¬ Fits t y f c N := by
  obtain ⟨y,hn,hr,hs,hf⟩ := obstruction (E := E) ht hm hz h
  exact ⟨y,hn,hr,hs,fun f hdiff => hf f (local_control hdiff)⟩

#print axioms relative
#print axioms extract
#print axioms Pairs.increasing
#print axioms Pairs.skip
#print axioms Pairs.first
#print axioms outside
#print axioms Pairs.second
#print axioms Pairs.nonneg
#print axioms Pairs.size
#print axioms Pairs.rapid
#print axioms Pairs.square_sum
#print axioms Pairs.jump
#print axioms Pairs.no_fit
#print axioms obstruction
#print axioms necessary
#print axioms local_control
#print axioms smooth_exclusion

end HorizonTrace.PowerGap
