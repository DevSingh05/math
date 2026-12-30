import Strip15Height
/-! Effective polynomial tests for intermediate pole heights. The
criterion permits an arbitrary offset parallel to the chosen edge.
Absolute positions along that edge never enter either inequality. -/
noncomputable section
namespace Five.Strip15
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {a h x y u p q v W D s T U : ℝ}

def Budget (T W D s : ℝ) :=
  s*(T^2+W+D*W/2) ≤ T ∧ s*(T^2/2+W+D*W) ≤ T

lemma afford (pt : 0<T) (pw : 0<W) (pd : 0≤D) (ps : 0<s)
    (b : Budget T W D s) : s ≤ 1/price T W D := by
  have pos : 0 < price T W D :=
    add_pos (by positivity : 0<W/T) (lt_of_lt_of_le
      (by positivity : 0<T+D*W/T/2) (le_max_left _ _))
  rw [le_div_iff₀ pos,price,bill,←max_add_add_left,mul_max_of_nonneg _ _ ps.le,max_le_iff]
  constructor
  · rw [←mul_le_mul_iff_left₀ pt,one_mul]
    field_simp
    linarith only [b.1]
  rw [←mul_le_mul_iff_left₀ pt,one_mul]
  field_simp
  linarith only [b.2]

theorem bounded (g : Strip h u v y q W) (d : |p-x| ≤ D) (ps : 0<s)
    (b : Budget (u+v) W D s) : s ≤ number (hull (family a h x y u p q v)) :=
  (afford (add_pos g.pu g.pv) g.pos ((abs_nonneg _).trans d) ps b).trans (fit g d)

def Room (T W D : ℝ) :=
  Budget T W D 1.0073

theorem sufficient (g : Strip h u v y q W) (d : |p-x| ≤ D ∨ W ≤ 0.0086*D)
    (b : Room (u+v) W D) : 1.0073 ≤ number (hull (family a h x y u p q v)) := by
  by_contra! low
  apply low.not_ge
  apply bounded g _ (by norm_num) b
  rcases d with k|k
  · exact k
  apply (small_separation g low).trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.0086)]
  linarith only [k]

theorem limit (g : Strip h u v y q W) (w : W≤0.055)
    (lt : 0.58≤u+v) (ht : u+v≤0.62) :
    1.0073 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply sufficient g (D:=0.055/0.0086) (Or.inr (by norm_num;linarith only [w]))
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem middle (g : Strip h u v y q W) (w : W≤0.05)
    (lt : 0.445≤u+v) (ht : u+v≤0.72) :
    1.0073 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply sufficient g (D:=0.05/0.0086) (Or.inr (by norm_num;linarith only [w]))
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem open_strip (g : Strip h u v y q W) (w : W≤0.0425)
    (lt : 0.3≤u+v) (ht : u+v≤0.81) :
    1.0073 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply sufficient g (D:=0.0425/0.0086) (Or.inr (by norm_num;linarith only [w]))
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem thin (g : Strip h u v y q W) (w : W≤0.03)
    (lt : 0.15≤u+v) (ht : u+v≤0.9) :
    1.0073 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply sufficient g (D:=0.03/0.0086) (Or.inr (by norm_num;linarith only [w]))
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem tiny (g : Strip h u v y q W) (w : W≤0.02)
    (lt : 0.07≤u+v) (ht : u+v≤0.945) :
    1.0073 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply sufficient g (D:=0.02/0.0086) (Or.inr (by norm_num;linarith only [w]))
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem unit (g : Strip h u v y q W) (w : W≤0.125)
    (lt : 0.3≤u+v) (ht : u+v≤0.7) (d : |p-x|≤1) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply bounded g d (by norm_num)
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem half (g : Strip h u v y q W) (w : W≤0.16)
    (lt : 0.3≤u+v) (ht : u+v≤0.7) (d : |p-x|≤0.5) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply bounded g d (by norm_num)
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem quarter (g : Strip h u v y q W) (w : W≤0.18)
    (lt : 0.3≤u+v) (ht : u+v≤0.7) (d : |p-x|≤0.25) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply bounded g d (by norm_num)
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem aligned (g : Strip h u v y q W) (w : W≤0.2)
    (lt : 0.3≤u+v) (ht : u+v≤0.7) (d : |p-x|≤0) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply bounded g d (by norm_num)
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

theorem window (g : Strip h u v y q W) (w : W≤0.2)
    (lt : 0.36≤u+v) (ht : u+v≤0.63) (d : |p-x|≤0.25) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have t := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr ht)
  apply bounded g d (by norm_num)
  constructor <;> norm_num <;> linarith only [w,t,lt,ht]

#print axioms bounded
#print axioms sufficient
#print axioms limit
#print axioms middle
#print axioms open_strip
#print axioms thin
#print axioms tiny
#print axioms unit
#print axioms half
#print axioms quarter
#print axioms aligned
#print axioms window
end Five.Strip15
