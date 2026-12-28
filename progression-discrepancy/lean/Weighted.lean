import Mathlib.Tactic.SplitIfs
import Lanes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max

open Real Finset
namespace Weighted
noncomputable section

theorem root_add {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hh : 0 ≤ h) :
    h + √(a+b+h^2) ≤ √(a+h^2) + √(b+h^2) := by
  have hmul : h * √(a+b+h^2) ≤ √(a+h^2) * √(b+h^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg ha hb]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,add_sq,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith

theorem bridge {a b r A h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A)
    (hh : 0 ≤ h) (hr : A*r^2 - 2*A*h*r ≤ a+b) :
    r ≤ √(a/A+h^2) + √(b/A+h^2) := by
  refine le_trans ?_ (root_add (by positivity) (by positivity) hh)
  have he : (r-h)^2 ≤ a/A+b/A+h^2 := by
    field_simp
    linarith
  have hs := sqrt_le_sqrt he
  rw [sqrt_sq_eq_abs] at hs
  linarith [le_abs_self (r-h)]

variable {ι : Type*}

theorem center (I : Finset ι) (hI : I.Nonempty) (S D : ι → ℝ) {A h : ℝ}
    (hA : 0 < A) (hh : 0 ≤ h) (hd : ∀ i ∈ I, 0 ≤ D i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, S j ≤ S i →
      A*(S i-S j)^2 - 2*A*h*(S i-S j) ≤ D i+D j) :
    ∃ c : ℝ, ∀ i ∈ I, A*(S i-c)^2 ≤ D i + A*h^2 := by
  let w (i : ι) := √(D i/A + h^2)
  obtain ⟨p,hp,hm⟩ := exists_max_image I (fun i => S i-w i) hI
  refine ⟨S p-w p,?_⟩
  intro i hi
  have hi' := hd i hi
  have hw : |S i-(S p-w p)| ≤ w i := by
    rw [abs_le]
    refine ⟨?_,by linarith only [hm i hi]⟩
    rcases le_total (S i) (S p) with he|he
    · have hc : S p - S i ≤ w p + w i :=
        bridge (hd p hp) hi' hA hh (hpair p hp i hi he)
      linarith only [hc]
    · have h1 : 0 ≤ w i := sqrt_nonneg _
      have h2 : 0 ≤ w p := sqrt_nonneg _
      linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,show (w i)^2 = D i/A+h^2 by unfold w; rw [sq_sqrt (by positivity)]] at hs
  field_simp at hs
  linarith

def d2 (x y : ℝ) := 1/2-(x-y)^2/2
def d3 (x y z : ℝ) := 2/3 - x^2-y^2-z^2 + (x+y+z)^2/3

theorem d2_point {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x+y-1| ≤ 1 ∧ |x+y-1| - |x+y-1|^2/2 ≤ d2 x y := by
  have hc : |x-y|+|x+y-1| ≤ 1 := by
    rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
    split <;> split <;> linarith
  have hb : |x-y| ≤ 1-|x+y-1| := by linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh
  unfold d2
  exact ⟨by linarith [abs_nonneg (x-y)],by linarith only [hh]⟩

theorem d2_pair {x y a b : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (he : a+b ≤ x+y) :
    (x+y-(a+b)) - (x+y-(a+b))^2/2 ≤ d2 x y + d2 a b := by
  obtain ⟨hu,hu'⟩ := d2_point hx hy
  obtain ⟨hv,hv'⟩ := d2_point ha hb
  rw [abs_eq_max_neg,max_def] at hu hu'
  rw [abs_eq_max_neg,max_def] at hv hv'
  split_ifs at * <;> nlinarith

theorem d3_point {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) :
    ∃ i : ℤ, 0 ≤ x+y+z-i ∧ x+y+z-i ≤ 1 ∧
      2/3*(x+y+z-i)*(1-(x+y+z-i)) ≤ d3 x y z := by
  unfold d3
  by_cases h : x+y+z ≤ 1
  · refine ⟨0,?_,?_,?_⟩ <;> push_cast
    · linarith
    · linarith
    · nlinarith [hx.1,hy.1,hz.1]
  by_cases h2 : x+y+z ≤ 2
  · refine ⟨1,?_,?_,?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith only [mul_nonneg (mul_nonneg hx.1 hy.1) hz.1,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hz.2)]
  refine ⟨2,?_,?_,?_⟩ <;> push_cast
  · linarith
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2)]

theorem d3_pair {x y z a b c : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (he : a+b+c ≤ x+y+z) (hw : x+y+z-(a+b+c)<1) :
    2/3*(x+y+z-(a+b+c))*(1-(x+y+z-(a+b+c))) ≤ d3 x y z + d3 a b c := by
  obtain ⟨i,hi,hi',h1⟩ := d3_point hx hy hz
  obtain ⟨j,hj,hj',h2⟩ := d3_point ha hb hc
  by_cases h : x+y+z = a+b+c
  · linarith only [h1,h2,mul_nonneg hi (sub_nonneg.mpr hi'),
      mul_nonneg hj (sub_nonneg.mpr hj'),show x+y+z-(a+b+c)=0 by linarith,
      show (x+y+z-(a+b+c))^2=0 by rw [h,sub_self];norm_num]
  have he1 := lt_of_le_of_ne he (Ne.symm h)
  have hl : j-1 < i := by exact_mod_cast (show (j:ℝ)-1 < i by linarith)
  have hu : i < j+2 := by exact_mod_cast (show (i:ℝ) < j+2 by linarith)
  rcases (show i = j ∨ i = j+1 by omega) with heq|heq
  · subst i
    linarith only [h1,h2,mul_nonneg hj (sub_nonneg.mpr hi')]
  · subst i
    push_cast at *
    linarith only [h1,h2,mul_nonneg hi (sub_nonneg.mpr hj')]

def h (A b c t : ℝ) := ((A+b)*t-c)/(2*A)

theorem from_dist (I : Finset ι) (hI : I.Nonempty) (S D : ι → ℝ) {A b c t : ℝ}
    (hA : 0 < A) (hb : 0 ≤ b) (hg : c ≤ (A+b)*t)
    (ht : ∀ i ∈ I, ∀ j ∈ I, S i - S j ≤ t)
    (hp : ∀ i ∈ I, ∀ j ∈ I, S j ≤ S i →
      c*(S i-S j) - b*(S i-S j)^2 ≤ D i+D j) :
    ∃ v : ℝ, ∀ i ∈ I, A*(S i-v)^2 ≤ D i + A*(h A b c t)^2 := by
  apply center I hI S D hA
  · exact div_nonneg (sub_nonneg.mpr hg) (by positivity)
  · intro i hi
    linarith only [hp i hi i hi le_rfl]
  intro i hi j hj hij
  have ht' := mul_nonneg (add_nonneg hA.le hb)
    (mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr (ht i hi j hj)))
  rw [show 2*A*h A b c t = (A+b)*t-c by unfold h;field_simp]
  linarith only [ht',hp i hi j hj hij]

open Lanes

def q2 : ℝ := 707107/1000000
def q3 : ℝ := 577351/1000000
def b2 (w : ℝ) := 1 + ((w+1)*q2 - 1)^2/(2*w+1)
def b3 (w : ℝ) := 8/9 + ((w+1)*q3 - 2/3)^2/(3*w+1)

theorem lane2 (I : Finset ι) (hI : I.Nonempty) (x y : ι → ℝ)
    {w : ℝ} (hw : 1 ≤ w)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1)
    (hs : ∀ i ∈ I, ∀ j ∈ I, x i+y i-(x j+y j) ≤ q2) :
    2*(var I x+var I y+w*var I (fun i => x i+y i)) ≤ b2 w := by
  have hA : 0 < w+1/2 := by linarith
  have hc : 1 ≤ (w+1/2+1/2)*q2 := by unfold q2;linarith
  obtain ⟨v,hv⟩ := from_dist I hI (fun i => x i+y i) (fun i => d2 (x i) (y i))
    hA (by norm_num : (0:ℝ) ≤ 1/2) hc hs (by
      intro i hi j hj he
      linarith only [d2_pair (hx i hi) (hy i hi) (hx j hj) (hy j hj) he])
  have hbound (i : ι) (hi : i ∈ I) :
      (x i-v/2)^2+(y i-v/2)^2+w*(x i+y i-v)^2 ≤ b2 w / 2 := by
    have he : 1/2+(w+1/2)*(h (w+1/2) (1/2) 1 q2)^2 = b2 w /2 := by
      have hp : 0 < 2*w+1 := by linarith
      unfold h b2
      field_simp
      ring
    rw [← he]
    have hv' := hv i hi
    unfold d2 at hv'
    linarith only [hv']
  have hp : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have h0 : 0 ≤ w := by linarith
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le_trans (add_le_add (add_le_add (min_center I hI x (v/2)) (min_center I hI y (v/2)))
    (mul_le_mul_of_nonneg_left (min_center I hI (fun i => x i+y i) v) h0))
  unfold avg
  rw [← add_div,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ (I.card:ℝ)]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hbound)

theorem lane3 (I : Finset ι) (hI : I.Nonempty) (x y z : ι → ℝ)
    {w : ℝ} (hw : 1 ≤ w)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1)
    (hs : ∀ i ∈ I, ∀ j ∈ I, x i+y i+z i-(x j+y j+z j) ≤ q3) :
    4/3*(var I x+var I y+var I z+w*var I (fun i => x i+y i+z i)) ≤ b3 w := by
  have hA : 0 < w+1/3 := by linarith
  have hc : 2/3 ≤ (w+1/3+2/3)*q3 := by unfold q3;linarith
  obtain ⟨v,hv⟩ := from_dist I hI (fun i => x i+y i+z i) (fun i => d3 (x i) (y i) (z i))
    hA (by norm_num : (0:ℝ) ≤ 2/3) hc hs (by
      intro i hi j hj he
      have hsmall := (hs i hi j hj).trans_lt (show q3 < 1 by norm_num [q3])
      linarith only [d3_pair (hx i hi) (hy i hi) (hz i hi)
        (hx j hj) (hy j hj) (hz j hj) he hsmall])
  have hbound (i : ι) (hi : i ∈ I) :
      (x i-v/3)^2+(y i-v/3)^2+(z i-v/3)^2+w*(x i+y i+z i-v)^2 ≤ b3 w / (4/3) := by
    have he : 2/3+(w+1/3)*(h (w+1/3) (2/3) (2/3) q3)^2 = b3 w / (4/3) := by
      have hp : 0 < 3*w+1 := by linarith
      unfold h b3
      field_simp
      ring
    rw [← he]
    have hv' := hv i hi
    unfold d3 at hv'
    linarith only [hv']
  have hp : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have h0 : 0 ≤ w := by linarith
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<4/3)]
  apply le_trans (add_le_add (add_le_add (add_le_add (min_center I hI x (v/3))
    (min_center I hI y (v/3))) (min_center I hI z (v/3)))
    (mul_le_mul_of_nonneg_left (min_center I hI (fun i => x i+y i+z i) v) h0))
  unfold avg
  rw [← add_div,← add_div,← mul_div_assoc,← add_div,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ (I.card:ℝ)]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hbound)
#print axioms lane2
#print axioms lane3
end
end Weighted
