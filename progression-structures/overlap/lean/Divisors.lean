import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The finite optimization in the spectral criterion of Moving.tex.
Columns are steps and rows are reduced denominators. The theorem
allows an arbitrary real matrix with no identically zero row.
-/
namespace DivisorTest
open Finset Filter Topology
noncomputable section
variable {Q D : Type*} [Fintype Q] [Fintype D]

def Feasible (a : Q → D → ℝ) (β : Q → ℝ) : Prop :=
  (∀ q, 0 < β q) ∧ ∀ d, ∑ q, a q d ^ 2 / β q ≤ 1

def Score (a : Q → D → ℝ) (p : D → ℝ) : ℝ :=
  ∑ q, Real.sqrt (∑ d, p d * a q d ^ 2)

omit [Fintype Q] in
/-- A version of Cauchy--Schwarz convenient for both the upper bound
and the test using disjoint sets of marked denominators. -/
theorem weighted (s : Finset Q) (x β : Q → ℝ) (hβ : ∀ q, 0 < β q) :
    (∑ q ∈ s, x q)^2 ≤ (∑ q ∈ s, β q) * ∑ q ∈ s, (x q)^2 / β q := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun q => Real.sqrt (β q))
    (fun q => x q / Real.sqrt (β q))
  have hh (q) : Real.sqrt (β q) * (x q / Real.sqrt (β q)) = x q := by
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hβ q)).ne'
  simpa only [hh, div_pow, Real.sq_sqrt (hβ _).le] using h

theorem weak (a : Q → D → ℝ) (p : D → ℝ) (hp : p ∈ stdSimplex ℝ D)
    (β : Q → ℝ) (hb : Feasible a β) : Score a p ^ 2 ≤ ∑ q, β q := by
  unfold Score
  apply (weighted _ _ β hb.1).trans
  have hn (q : Q) : 0 ≤ ∑ d, p d * a q d ^ 2 :=
    sum_nonneg (fun d _ => mul_nonneg (hp.1 d) (sq_nonneg _))
  suffices h : ∑ q, (Real.sqrt (∑ d, p d * a q d ^ 2))^2 / β q ≤ 1 from
    mul_le_of_le_one_right (sum_nonneg (fun q _ => (hb.1 q).le)) h
  simp only [Real.sq_sqrt (hn _), sum_div, mul_div_assoc]
  rw [sum_comm]
  calc
    _ = ∑ d, p d * (∑ q, a q d ^ 2 / β q) := by simp only [mul_sum]
    _ ≤ ∑ d, p d := sum_le_sum (fun d _ => mul_le_of_le_one_right (hp.1 d) (hb.2 d))
    _ = 1 := hp.2

private theorem slope (s z : Q → ℝ) (hs : ∀ q, 0 < s q)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
       ∑ q, Real.sqrt ((1-t)*s q^2 + t*z q^2) ≤ ∑ q, s q) :
    ∑ q, z q ^ 2 / s q ≤ ∑ q, s q := by
  let f (q : Q) (t : ℝ) := Real.sqrt ((1-t)*s q^2 + t*z q^2)
  have hd (q : Q) : HasDerivAt (f q) ((z q ^ 2 / s q - s q) / 2) 0 := by
    have h₁ := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).mul_const
      (s q ^ 2)).add ((hasDerivAt_id' (0:ℝ)).mul_const (z q ^ 2))
    have h₂ := h₁.sqrt (by simpa using pow_ne_zero 2 (hs q).ne')
    simp only [Pi.add_apply, Pi.sub_apply, sub_zero, one_mul, zero_mul, add_zero, Real.sqrt_sq (hs q).le] at h₂
    convert h₂ using 1
    field_simp [(hs q).ne']
    ring
  have ha : HasDerivAt (fun t => ∑ q, f q t) (∑ q, (z q ^ 2 / s q - s q) / 2) 0 :=
    HasDerivAt.fun_sum (fun q _ => hd q)
  have h0 (q) : f q 0 = s q := by simp [f, Real.sqrt_sq (hs q).le]
  have he : ∑ q, (z q ^ 2 / s q - s q) / 2 ≤ 0 := by
    refine le_of_tendsto ha.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    simp only [zero_add, h0, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
      (sub_nonpos.mpr (h t ht.1 ht.2))
  rw [← sum_div, sum_sub_distrib] at he
  linarith

private theorem positive (s z : Q → ℝ) (hs : ∀ q, 0 ≤ s q)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
       ∑ q, Real.sqrt ((1-t)*s q^2 + t*z q^2) ≤ ∑ q, s q)
    (q : Q) (hz : z q ≠ 0) : 0 < s q := by
  classical
  by_contra! hf
  have hq := le_antisymm hf (hs q)
  let T := ∑ i, s i
  have hT : 0 ≤ T := sum_nonneg (fun i _ => hs i)
  obtain ⟨t,ht,hl⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num)
      (show 0 < (z q)^2 / (T^2 + 1) by positivity))
  obtain ⟨ht1, hb⟩ := lt_min_iff.mp hl
  have hg : (1-t)*T + Real.sqrt (t*z q^2) ≤ T := by
    calc
      _ = ∑ i, ((1-t)*s i + if i=q then Real.sqrt (t*z q^2) else 0) := by
        simp [sum_add_distrib, ← mul_sum,T]
      _ ≤ ∑ i, Real.sqrt ((1-t)*s i^2 + t*z i^2) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i=q
        · simp [hi,hq]
        rw [if_neg hi, add_zero]
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right (show (1-t)^2 ≤ 1-t by nlinarith)
          (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := h t ht ht1
  have hp : Real.sqrt (t*z q^2) ≤ t*T := by linarith
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
  rw [Real.sq_sqrt (by positivity), mul_pow] at hh
  have hz' := (lt_div_iff₀ (by positivity : 0 < T^2 + 1)).mp hb
  nlinarith [mul_lt_mul_of_pos_left hz' ht]

/-- The best total budget is attained, and is equal to a dual score.
For the divisor test take a q d = φ(q)/(d g(d)) when q divides d and 0 otherwise. -/
theorem optimum [Nonempty D] [Nonempty Q] (a : Q → D → ℝ)
    (ha : ∀ q, ∃ d, a q d ≠ 0) :
    ∃ p ∈ stdSimplex ℝ D, ∃ β, Feasible a β ∧ Score a p ^ 2 = ∑ q, β q := by
  classical
  have hc : Continuous (Score a) := by unfold Score; fun_prop
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨p, hp, hm⟩ := (isCompact_stdSimplex ℝ D).exists_isMaxOn
    ⟨_, single_mem_stdSimplex ℝ d₀⟩ hc.continuousOn
  let s (q : Q) := Real.sqrt (∑ d, p d * a q d ^ 2)
  have hs (q) : 0 ≤ s q := Real.sqrt_nonneg _
  have hsq (q) : (s q)^2 = ∑ d, p d * a q d ^ 2 :=
    Real.sq_sqrt (sum_nonneg (fun d _ => mul_nonneg (hp.1 d) (sq_nonneg _)))
  have hseg (d : D) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      ∑ q, Real.sqrt ((1-t)*s q^2 + t*(a q d)^2) ≤ ∑ q, s q := by
    have hx := convex_stdSimplex ℝ D hp (single_mem_stdSimplex ℝ d)
      (sub_nonneg.mpr ht1.le) ht.le (sub_add_cancel 1 t)
    apply le_of_eq_of_le _ (hm hx)
    unfold Score
    apply sum_congr rfl
    intro q _
    congr 1
    simp [Pi.single_apply, hsq, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hsp (q) : 0 < s q := by
    obtain ⟨d, hd⟩ := ha q
    exact positive s (fun i => a i d) hs (hseg d) q hd
  let T := ∑ q, s q
  have hT : 0 < T := sum_pos (fun i _ => hsp i) univ_nonempty
  refine ⟨p,hp,fun q => T*s q, ⟨fun q => mul_pos hT (hsp q), ?_⟩, ?_⟩
  · intro d
    have hl : (∑ q, (a q d)^2/s q) / T ≤ 1 :=
      (div_le_one hT).mpr (slope s (fun i => a i d) hsp (hseg d))
    rw [sum_div] at hl
    simpa only [div_mul_eq_div_div_swap] using hl
  · rw [← mul_sum, sq]
    rfl

theorem marked (a : Q → D → ℝ) (β : Q → ℝ) (hb : Feasible a β)
    (U : D → Finset Q) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∑ d, (∑ q ∈ U d, a q d)^2 ≤ ∑ q, β q := by
  classical
  calc
    _ ≤ ∑ d, ∑ q ∈ U d, β q := by
      refine sum_le_sum fun d _ => (weighted (U d) (fun q => a q d) β hb.1).trans ?_
      apply mul_le_of_le_one_right (sum_nonneg fun q _ => (hb.1 q).le)
      apply le_trans _ (hb.2 d)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun q _ _ => div_nonneg (sq_nonneg _) (hb.1 q).le)
    _ = ∑ q ∈ univ.biUnion U, β q :=
      (sum_biUnion (fun i _ j _ hij => hd i j hij)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hb.1 i).le)

end
end DivisorTest

#print axioms DivisorTest.weak
#print axioms DivisorTest.optimum
#print axioms DivisorTest.marked
