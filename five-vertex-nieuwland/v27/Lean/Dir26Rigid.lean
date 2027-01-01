import Dir26Record
/-! Two of the certified triangles force conflicting requirements on the
horizontal shear. The directions cannot be identified while keeping these
two normalized labels, even if each may shorten its own width. -/
noncomputable section
namespace Five.Dir26Record
open Tetra Real
open Grid16 (trial)
open Bulk20 (Lin eval marks)
open Offset24 (Tile test first second)
set_option maxHeartbeats 7600000
set_option maxRecDepth 35000

def shear (r s : ℝ) := r*(1872/512)+s*(-624/512)
def shadowSq (x y : ℝ) :=
  let a := x+173/512*y
  let h := 355/512*y
  let d : ℝ := 1872/512
  let e : ℝ := -624/512
  let t : ℝ := 2296/512
  a^2+h^2-(a*d+h*e)^2/(d^2+e^2+t^2)

lemma perpendicular (x y z : ℝ) :
    shadowSq x y ≤
      (x+173/512*y-z*(1872/512))^2+(355/512*y-z*(-624/512))^2+(z*(2296/512))^2 := by
  unfold shadowSq
  dsimp only
  let l : ℝ := (1872/512)^2+(-624/512)^2+(2296/512)^2
  let g := (x+173/512*y)*(1872/512)+(355/512*y)*(-624/512)
  have h := sq_nonneg (l*z-g)
  unfold l g at h
  norm_num at h ⊢
  linarith only [h]

lemma at_center {r s w : ℝ} {m : Tile} (o : r^2+s^2=1) (p : test parent w r s (-1) m)
    (x y : ℝ) (ne : x≠0 ∨ y≠0) :
    trial^2*shadowSq x y <
      (eval (first m w) x y+eval (second m (-1)) x y*shear r s)^2+
      (eval (second m (-1)) x y*(2296/512))^2 := by
  obtain ⟨M,k,tk,cert⟩ := p
  have loc : Bulk20.contains parent (173/512) (355/512) (1872/512) (-624/512) (2296/512) :=
    by norm_num [Bulk20.contains,parent]
  have f := Metric22.sound o ((sq_nonneg _).trans tk) loc cert ne
  unfold Metric22.cost at f
  refine lt_of_le_of_lt ?_ (sub_pos.mp f)
  have q := mul_le_mul_of_nonneg_left (perpendicular x y (eval M x y)) (sq_nonneg trial)
  exact q.trans (mul_le_mul_of_nonneg_right tk (by positivity))

lemma conflict {g w W : ℝ} (lo : -3.855≤g) (hi : g≤3.855) (pw : 0<w) (sw : w≤1)
    (pW : 0<W) (sW : W≤1)
    (f : 567^2 < (107*w+129*g)^2)
    (k : 786^2 < (973*W-44*g)^2)
    (m : 182^2 < (789*W-172*g)^2) : False := by
  have t : 567 < 107*w+129*g := by
    by_contra! bad
    linarith only [f,mul_nonneg (sub_nonneg.mpr bad)
      (show 0≤567+(107*w+129*g) by linarith only [lo,pw])]
  have u : 786 < 973*W-44*g := by
    by_contra! bad
    linarith only [k,mul_nonneg (sub_nonneg.mpr bad)
      (show 0≤786+(973*W-44*g) by linarith only [hi,pW])]
  have a : 0≤182-(789*W-172*g) := by linarith only [sW,t,sw]
  have b : 0≤182+(789*W-172*g) := by linarith only [hi,u]
  linarith only [m,mul_nonneg a b]

theorem no_common_direction {r s w W : ℝ}
    (o : r^2+s^2=1) (pw : 0<w) (sw : w≤1) (pW : 0<W) (sW : W≤1)
    (low : test parent w r s (-1) (tile 0 0 true))
    (high : test parent W r s (-1) (tile 1 1 true)) : False := by
  have abs_g : |shear r s|≤3.855 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,shear]
    linarith only [o,sq_nonneg (r*(-624/512)-s*(1872/512))]
  obtain ⟨a,b⟩ := abs_le.mp abs_g
  have f := at_center o low 1 0 (Or.inl one_ne_zero)
  have k := at_center o high 1 0 (Or.inl one_ne_zero)
  have m := at_center o high 0 1 (Or.inr one_ne_zero)
  norm_num [tile,offsets,trial,first,second,eval,marks,shadowSq] at f k m
  refine conflict a b pw sw pW sW ?_ ?_ ?_
  · linarith only [f]
  · linarith only [k]
  linarith only [m]

theorem no_shared_row {r s w W : ℝ} (o : r^2+s^2=1)
    (pw : 0<w) (sw : w≤Band22.floor parent r s)
    (pW : 0<W) (sW : W≤Band22.floor parent r s)
    (low : test parent w r s (-1) (tile 0 0 true))
    (high : test parent W r s (-1) (tile 1 1 true)) : False := by
  have loc : Bulk20.contains parent (173/512) (355/512) (1872/512) (-624/512) (2296/512) :=
    by norm_num [Bulk20.contains,parent]
  have ceil : Band22.floor parent r s ≤ 1 := by
    apply (Band22.available loc).trans
    exact max_le (by simpa using Cap22.span o 1 0 (by norm_num))
      (max_le (Cap22.span o _ _ (by norm_num)) (Cap22.span o _ _ (by norm_num)))
  exact no_common_direction o pw (sw.trans ceil) pW (sW.trans ceil) low high
#print axioms no_common_direction
#print axioms no_shared_row
end Five.Dir26Record
