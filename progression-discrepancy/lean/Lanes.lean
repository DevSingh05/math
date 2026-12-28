import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Simultaneous variance bounds for lanes of one progression.
All variables in the geometric inequalities are scaled to the unit interval.
-/

namespace Lanes
open Finset
noncomputable section

def t : ℝ := 70711/100000
def slope (w : ℝ) := (w+1-1/t)/(2*w+1)
def centre (w a : ℝ) := slope w * (t-2*a)
def radius (w : ℝ) := 1/2 + (2*w+1)/2 * (slope w * t)^2

theorem pair_arc {w a z : ℝ} (hw : w = 8 ∨ w = 2) (ha : 0 ≤ a) (ht : a ≤ t)
    (hz : 0 ≤ z) (hu : z ≤ t-a) :
    (1-z)^2/2+(w+1/2)*(z-centre w a)^2 ≤ radius w := by
  have h1 := mul_nonneg ha (sub_nonneg.mpr ht)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hu)
  have h3 := mul_nonneg hz (sub_nonneg.mpr hu)
  have h4 : 0 ≤ 2*(w+1-1/t)^2/(2*w+1)-(w+1-2/t) := by
    rcases hw with rfl | rfl <;> norm_num [t]
  have h5 : 0 ≤ w+1-2/t := by
    rcases hw with rfl | rfl <;> norm_num [t]
  have h6 : 0 ≤ w+1 := by rcases hw with rfl | rfl <;> norm_num
  have h7 := mul_nonneg h4 h1
  have h8 := mul_nonneg h5 h2
  have h9 := mul_nonneg h6 h3
  rcases hw with rfl | rfl <;>
    norm_num [centre, radius, slope, t] at h7 h8 h9 ⊢ <;>
    linarith only [h7,h8,h9]

theorem pair_radius {w : ℝ} (hw : w=8 ∨ w=2) :
    radius w ≤ if w=8 then 13463/10000 else 626/1000 := by
  rcases hw with rfl | rfl <;> norm_num [radius,slope,t]

theorem pair_strip {w a r x y : ℝ}
    (hw : w = 8 ∨ w = 2) (ha : 0 ≤ a) (ht : a ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hl : -a ≤ x+y-1-r) (hu : x+y-1-r ≤ t-a)
    (hmove : |x+y-1-r| ≤ |x+y-1|) :
    (x-(1+r+centre w a)/2)^2+(y-(1+r+centre w a)/2)^2+
       w*(x+y-(1+r+centre w a))^2 ≤ radius w := by
  have hbound : |x-y| + |x+y-1| ≤ 1 := by
    rw [abs_eq_max_neg, abs_eq_max_neg]
    simp only [max_def]
    split <;> split <;> linarith
  have hs : (x-y)^2 ≤ (1-|x+y-1-r|)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  have hcore : (1-|x+y-1-r|)^2/2 +
      (w+1/2)*(x+y-1-r-centre w a)^2 ≤ radius w := by
    rcases le_total 0 (x+y-1-r) with h | h
    · rw [abs_of_nonneg h]
      exact pair_arc hw ha ht h hu
    · rw [abs_of_nonpos h]
      have h' := pair_arc (w:=w) (a:=t-a) (z:=-(x+y-1-r)) hw (by linarith)
        (by linarith) (by linarith) (by linarith)
      have he : centre w (t-a) = -centre w a := by unfold centre; ring
      rw [he] at h'
      linarith only [h']
  linarith only [hs,hcore]

#print axioms pair_arc
#print axioms pair_radius
#print axioms pair_strip

theorem translate_strip (b : ℝ) :
    ∃ a r : ℝ, 0 ≤ a ∧ a ≤ t ∧
      ∀ s ∈ Set.Icc b (b+t), -a ≤ s-r ∧ s-r ≤ t-a ∧ |s-r| ≤ |s| := by
  have h : 0 ≤ t := by norm_num [t]
  by_cases hp : 0 ≤ b
  · refine ⟨0,b,le_rfl,h,?_⟩
    rintro s ⟨hl,hu⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ s-b),abs_of_nonneg (by linarith : 0 ≤ s)]
    exact ⟨by linarith,by linarith,by linarith⟩
  by_cases hn : b+t ≤ 0
  · refine ⟨t,b+t,h,le_rfl,?_⟩
    rintro s ⟨hl,hu⟩
    rw [abs_of_nonpos (by linarith : s-(b+t) ≤ 0),abs_of_nonpos (by linarith : s ≤ 0)]
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨-b,0,by linarith,by linarith,?_⟩
  rintro s ⟨hl,hu⟩
  exact ⟨by linarith,by linarith,by simp⟩

theorem pair_enclosure {w : ℝ} (hw : w = 8 ∨ w = 2) (b : ℝ) :
    ∃ v : ℝ, ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    b ≤ x+y → x+y ≤ b+t →
    (x-v)^2+(y-v)^2+w*(x+y-2*v)^2 ≤ if w=8 then 13463/10000 else 626/1000 := by
  obtain ⟨a,r,ha,ht,hs⟩ := translate_strip (b-1)
  refine ⟨(1+r+centre w a)/2,?_⟩
  intro x y hx hx' hy hy' h1 h2
  obtain ⟨hl,hu,hm⟩ := hs (x+y-1) ⟨by linarith, by linarith⟩
  rw [show 2*((1+r+centre w a)/2) = 1+r+centre w a by ring]
  exact (pair_strip hw ha ht hx hx' hy hy' hl hu hm).trans (pair_radius hw)

theorem triple_low {x y z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hs : x+y+z ≤ 5/3) :
    (x-1/3)^2+(y-1/3)^2+(z-1/3)^2 ≤ 2/3 := by
  by_cases h : x+y+z ≤ 1
  · nlinarith only [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz,
      mul_nonneg (show 0 ≤ 1-x-y-z by linarith) (show 0 ≤ x+y+z+1/3 by linarith)]
  · have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
      (sub_nonneg.mpr hz')
    have h2 := mul_nonneg (mul_nonneg hx hy) hz
    linarith only [h1,h2,mul_nonneg (show 0 ≤ x+y+z-1 by linarith)
       (show 0 ≤ 5/3-(x+y+z) by linarith)]

theorem triple_enclosure (b : ℝ) :
    ∃ v : ℝ, ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    b ≤ x+y+z → x+y+z ≤ b+2/3 →
    (x-v)^2+(y-v)^2+(z-v)^2 ≤ 2/3 := by
  by_cases h : b ≤ 1
  · refine ⟨1/3,?_⟩
    intro x y z hx hx' hy hy' hz hz' hl hu
    exact triple_low hx hx' hy hy' hz hz' (by linarith)
  by_cases h' : 4/3 ≤ b
  · refine ⟨2/3,?_⟩
    intro x y z hx hx' hy hy' hz hz' hl hu
    have hh := triple_low (x:=1-x) (y:=1-y) (z:=1-z)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith only [hh]
  refine ⟨b-2/3,?_⟩
  intro x y z hx hx' hy hy' hz hz' hl hu
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
    (sub_nonneg.mpr hz')
  have h2 := mul_nonneg (mul_nonneg hx hy) hz
  linarith only [h1,h2, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    mul_nonneg (show 0 ≤ b-1 by linarith) (show 0 ≤ 4/3-b by linarith)]

#print axioms translate_strip
#print axioms pair_enclosure
#print axioms triple_low
#print axioms triple_enclosure

variable {ι : Type*}
def avg (I : Finset ι) (x : ι → ℝ) := (∑ i ∈ I, x i) / I.card
def var (I : Finset ι) (x : ι → ℝ) :=
  avg I (fun i => (x i - avg I x)^2)

theorem min_center (I : Finset ι) (hne : I.Nonempty) (x : ι → ℝ) (v : ℝ) :
    var I x ≤ avg I (fun i => (x i - v)^2) := by
  have hp : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hne
  have he : ∑ i ∈ I, x i = I.card * avg I x := by
    unfold avg
    field_simp
  have hh :
      ∑ i ∈ I, ((x i-v)^2 - (x i-avg I x)^2) =
         I.card * (avg I x-v)^2 := by
    calc
      _ = ∑ i ∈ I, (2*(avg I x-v)*x i + (v^2-(avg I x)^2)) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,he]; ring
  rw [sum_sub_distrib] at hh
  apply div_le_div_of_nonneg_right _ hp.le
  exact sub_nonneg.mp (hh.ge.trans' (mul_nonneg hp.le (sq_nonneg _)))

theorem pair_var (I : Finset ι) (hne : I.Nonempty) (x y : ι → ℝ)
    {w b : ℝ} (hw : w = 8 ∨ w = 2)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1)
    (hs : ∀ i ∈ I, b ≤ x i+y i ∧ x i+y i ≤ b+t) :
    var I x+var I y+w*var I (fun i => x i+y i) ≤
       if w=8 then 13463/10000 else 626/1000 := by
  have h0 : 0 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  obtain ⟨v,hv⟩ := pair_enclosure hw b
  have hp : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hne
  apply le_trans (add_le_add (add_le_add (min_center I hne x v) (min_center I hne y v))
    (mul_le_mul_of_nonneg_left (min_center I hne (fun i => x i+y i) (2*v)) h0))
  unfold avg
  rw [← add_div,← mul_div_assoc,← add_div, mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ (I.card:ℝ)]
  apply le_trans _ (show (∑ _i ∈ I, (if w=8 then (13463:ℝ)/10000 else 626/1000)) =
     I.card * (if w=8 then (13463:ℝ)/10000 else 626/1000) by rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun i hi => ?_
  exact hv _ _ (hx i hi).1 (hx i hi).2 (hy i hi).1 (hy i hi).2 (hs i hi).1 (hs i hi).2

theorem triple_var (I : Finset ι) (hne : I.Nonempty) (x y z : ι → ℝ) {b : ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1)
    (hs : ∀ i ∈ I, b ≤ x i+y i+z i ∧ x i+y i+z i ≤ b+2/3) :
    var I x+var I y+var I z ≤ 2/3 := by
  obtain ⟨v,hv⟩ := triple_enclosure b
  have hp : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hne
  apply le_trans (add_le_add (add_le_add (min_center I hne x v) (min_center I hne y v))
    (min_center I hne z v))
  unfold avg
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ (I.card:ℝ)]
  apply le_trans _ (show (∑ _i ∈ I, (2:ℝ)/3) = I.card * ((2:ℝ)/3) by rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun i hi => ?_
  exact hv _ _ _ (hx i hi).1 (hx i hi).2 (hy i hi).1 (hy i hi).2 (hz i hi).1 (hz i hi).2
    (hs i hi).1 (hs i hi).2

#print axioms min_center
#print axioms pair_var
#print axioms triple_var
end
end Lanes
