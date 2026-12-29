import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Finite calculations for the comparison on all divisors.
The digit indexing of the residue classes and the time limit are
given in the accompanying proof. -/
noncomputable section
namespace TreePrice
open Finset

theorem unit_pair {t : ℝ} (h : |t| ≤ 2) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = ↑t := by
  let y := Real.sqrt (1-(t/2)^2)
  have hy : y^2 = 1-(t/2)^2 := by
    apply Real.sq_sqrt
    obtain ⟨hl,hr⟩ := abs_le.mp h
    nlinarith
  refine ⟨⟨t/2,y⟩,⟨t/2,-y⟩,?_,?_,?_⟩
  · have hn := Complex.sq_norm (⟨t/2,y⟩ : ℂ)
    rw [Complex.normSq_apply] at hn
    change ‖(⟨t/2,y⟩ : ℂ)‖^2 = t/2*(t/2)+y*y at hn
    nlinarith [norm_nonneg (⟨t/2,y⟩ : ℂ)]
  · have hn := Complex.sq_norm (⟨t/2,-y⟩ : ℂ)
    rw [Complex.normSq_apply] at hn
    change ‖(⟨t/2,-y⟩ : ℂ)‖^2 = t/2*(t/2)+ -y*(-y) at hn
    nlinarith [norm_nonneg (⟨t/2,-y⟩ : ℂ)]
  · apply Complex.ext
    · change t/2+t/2=t
      ring
    · change y + -y = 0
      ring

theorem digits (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ ∑ j, z j = ↑r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      obtain ⟨u,v,hu,hv,hs⟩ := unit_pair (t:=r) (by rw [abs_of_nonneg h0]; linarith)
      refine ⟨![u,v],?_,?_⟩
      · intro j; fin_cases j <;> simp [hu,hv]
      · simpa [Fin.sum_univ_succ] using hs
    | 3 =>
      obtain ⟨u,v,hu,hv,hs⟩ := unit_pair (t:=r-1) (by rw [abs_le]; constructor <;> linarith)
      refine ⟨![1,u,v],?_,?_⟩
      · intro j; fin_cases j <;> simp [hu,hv]
      · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
                   Finset.univ_eq_empty, sum_empty, add_zero]
        rw [hs]
        push_cast
        ring
    | m+4 =>
      obtain ⟨z,hz,hs⟩ := ih (m+2) (by omega) (by omega)
      refine ⟨Fin.cons 1 (Fin.cons (-1) z),?_,?_⟩
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [hz]
      · simp [Fin.sum_univ_succ,hs]

theorem digit_choice (n : ℕ) (h : 2 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ ∑ j, z j = ↑((Real.sqrt n)⁻¹) := by
  refine digits n h (by positivity) ?_
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))

theorem box_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (z : (i : ι) → Fin (n i) → ℂ)
    (t : (i : ι) → Finset (Fin (n i))) (b : ι → ℝ)
    (h : ∀ i, ‖∑ j ∈ t i, z i j‖ = b i) :
    ‖∑ x ∈ Fintype.piFinset t, ∏ i, z i (x i)‖ = ∏ i, b i := by
  rw [← Finset.prod_univ_sum t z, norm_prod]
  exact prod_congr rfl (fun i _ => h i)

theorem all_boxes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i) :
    ∃ z : ((i : ι) → Fin (n i)) → ℂ,
      (∀ x, ‖z x‖ = 1) ∧
      ∀ t : (i : ι) → Finset (Fin (n i)),
      (∀ i, t i = univ ∨ ∃ j, t i = {j}) →
      ‖∑ x ∈ Fintype.piFinset t, z x‖ =
      ∏ i, (Real.sqrt ((t i).card : ℝ))⁻¹ := by
  choose c h using fun i => digit_choice (n i) (hn i)
  refine ⟨fun x => ∏ i, c i (x i), ?_, ?_⟩
  · intro x
    rw [norm_prod]
    exact prod_eq_one fun i _ => (h i).1 (x i)
  intro t ht
  apply box_sum c t
  intro i
  rcases ht i with h' | ⟨j,h'⟩
  · rw [h', (h i).2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), card_univ, Fintype.card_fin]
  · rw [h', sum_singleton, (h i).1, card_singleton]
    norm_num

theorem scaling {L q : ℝ} (hq : 0 < q) (hL : 0 < L) (z : ℂ)
    (hz : ‖z‖ = (Real.sqrt (L / q))⁻¹) :
    ‖(↑(Real.sqrt L) : ℂ) * z‖ = Real.sqrt q := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      hz, Real.sqrt_div hL.le]
  field_simp

def u (x _y : ℝ) := Real.sqrt 3*x/3
def v (x y : ℝ) := -Real.sqrt 3*x/6+y/2
def w (x y : ℝ) := -Real.sqrt 3*x/6-y/2

theorem centred (x y : ℝ) : u x y + v x y + w x y = 0 := by
  unfold u v w
  ring

theorem diameter (x y : ℝ) :
    (u x y-v x y)^2 ≤ x^2+y^2 ∧
    (v x y-w x y)^2 ≤ x^2+y^2 ∧
    (w x y-u x y)^2 ≤ x^2+y^2 := by
  unfold u v w
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hx,hy⟩ := And.intro (congrArg (fun t : ℝ => t*x^2) h)
                                (congrArg (fun t : ℝ => t*y^2) h)
  constructor
  · nlinarith [sq_nonneg (x+Real.sqrt 3*y)]
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg (x-Real.sqrt 3*y)]

theorem average (x y : ℝ) :
    4*(u x y^2 + v x y^2 + w x y^2)/3 = (2/3)*(x^2+y^2) := by
  unfold u v w
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith only [congrArg (fun t : ℝ => t*x^2) h]

theorem rounded {a b k : ℤ} {x y : ℝ} (hx : |(a:ℝ)-x| ≤ 1)
    (hy : |(b:ℝ)-y| ≤ 1) (hd : |x-y| ≤ 1/2)
    (ho : a-b = 2*k+1) : a-b = 1 ∨ a-b = -1 := by
  have ht : |(a:ℝ) - b| ≤ 5/2 := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [abs_le] at ht
  have hu : -3 < a-b ∧ a-b < 3 := by
    exact_mod_cast (show (-3:ℝ) < (a:ℝ)-b ∧ (a:ℝ)-b < 3 by constructor <;> linarith)
  omega

theorem smoothed {R : ℕ} (hR : R ≠ 0) (g : ℤ → ℝ) (n : ℤ)
    (h : |g (n+R) - g n| ≤ R / (2:ℝ)) :
    |((∑ j ∈ range R, g (n+(j:ℤ)+1)) - ∑ j ∈ range R, g (n+(j:ℤ))) / R| ≤ 1/2 := by
  have ident : (∑ j ∈ range R, g (n+(j:ℤ)+1)) - (∑ j ∈ range R, g (n+(j:ℤ))) =
      g (n+R) - g n := by
    rw [← sum_sub_distrib]
    simpa [add_assoc] using (sum_range_sub (fun j : ℕ => g (n+j)) R)
  rw [ident, abs_div, abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem room {L D q s : ℝ} (hD : 0 < D) (hq : D ≤ q)
    (h : 4*L ≤ s*D*Real.sqrt D) (hs : 0 ≤ s) :
    (1-s)*Real.sqrt q+4*L/q ≤ Real.sqrt q := by
  have hm : 4*L ≤ s*q*Real.sqrt q := by
    apply h.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq hs) (Real.sqrt_le_sqrt hq)
      (Real.sqrt_nonneg _) (mul_nonneg hs (hD.le.trans hq))
  have hq' : 0 < q := hD.trans_le hq
  have hg : 4*L/q ≤ s*Real.sqrt q := by
    rw [div_le_iff₀ hq']
    linarith
  linarith

theorem assembly {ι : Type*} (I : Finset ι) (weight cost share : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i)
    (hc : ∀ i ∈ I, 2/3*share i ≤ cost i) :
    2/3*(∑ i ∈ I, weight i*share i) ≤ ∑ i ∈ I, weight i*cost i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)

theorem bound {C B : ℝ} (hC : 2/3 ≤ C)
    (h : B^2*C/4 < (27393/4000)/(2*Real.pi^2)) :
    B < 144279/100000 := by
  have hh : (27393/4000:ℝ)/(2*Real.pi^2) < (144279/100000)^2/6 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_gt_d20]
  nlinarith [mul_le_mul_of_nonneg_left hC (sq_nonneg B)]

#print axioms unit_pair
#print axioms digits
#print axioms digit_choice
#print axioms box_sum
#print axioms all_boxes
#print axioms scaling
#print axioms centred
#print axioms diameter
#print axioms average
#print axioms rounded
#print axioms smoothed
#print axioms room
#print axioms assembly
#print axioms bound
end TreePrice
