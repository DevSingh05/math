import Passage13

/-! A direct rectangular fit remains well-conditioned when both
heights vanish. Only the equatorial triangle is used for the host. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Tetra.Expansion
open Ana12 (T a0 a1 a2)
open Shape13 (body)
set_option maxHeartbeats 4300000
set_option maxRecDepth 24000

lemma component {P Q : Solid} {d : ℝ} (m : dist Q P ≤ d) (i : Vertex) (j : Fin 3) :
    |Q i j - P i j| ≤ d := by
  have u := (Q i - P i).norm_apply_le j
  rw [Real.norm_eq_abs,←dist_eq_norm] at u
  exact u.trans ((dist_le_pi_dist _ _ i).trans m)

lemma product_error {a b c d : ℝ} (p : |a-c| ≤ 0.00001) (q : |b-d| ≤ 0.00001)
    (x : |c| ≤ 2) (y : |d| ≤ 2) : |a*b-c*d| ≤ 0.000041 := by
  have v := abs_sub_le b d 0
  rw [sub_zero,sub_zero] at v
  have u : |b| ≤ 2.00001 := by linarith only [v,q,y]
  have g := mul_le_mul p u (abs_nonneg _) (by norm_num)
  have h := mul_le_mul x q (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at g h
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  exact (abs_add_le _ _).trans (by linarith only [g,h])

def moved (a b : Plane) := |a.1-b.1| ≤ 0.00001 ∧ |a.2-b.2| ≤ 0.00001
def small (a : Plane) := |a.1| ≤ 1 ∧ |a.2| ≤ 1
lemma stable_area {u v x y p : Plane} (mx : moved u x) (my : moved v y)
    (hx : small x) (hy : small y) (hp : small p) (cost : 0.0001 ≤ Five.area x y p) :
    0 < Five.area u v p := by
  have g (i j : ℝ) (k : |i| ≤ 1) (l : |j| ≤ 1) : |i-j| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  have a := product_error (a:=u.1-p.1) (c:=x.1-p.1) (b:=v.2-p.2) (d:=y.2-p.2)
    (by simpa using mx.1) (by simpa using my.2) (g _ _ hx.1 hp.1) (g _ _ hy.2 hp.2)
  have b := product_error (a:=u.2-p.2) (c:=x.2-p.2) (b:=v.1-p.1) (d:=y.1-p.1)
    (by simpa using mx.2) (by simpa using my.1) (g _ _ hx.2 hp.2) (g _ _ hy.1 hp.1)
  unfold Five.area at cost ⊢
  linarith only [cost,abs_le.mp a,abs_le.mp b]

lemma rectangle {S : Set Plane} {a b c p : Plane} (cv : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ma : moved a a0) (mb : moved b a1) (mc : moved c a2)
    (x : |p.1| ≤ 0.757) (yl : -0.4996 ≤ p.2) (yu : p.2 ≤ -0.328) : p ∈ S := by
  have q : small p := ⟨by linarith, by rw [abs_le];constructor <;> linarith⟩
  have sa : small a0 := by
    norm_num [small,a0,abs_le];constructor <;>linarith only [Ana12.thi,Ana12.tlo]
  have sb : small a1 := by
    norm_num [small,a1,abs_le];constructor <;>linarith only [Ana12.thi,Ana12.tlo]
  have sc : small a2 := by norm_num [small,a2]
  have m : 0 < Five.area a b p := by
    apply stable_area ma mb sa sb q
    dsimp [Five.area,a0,a1]
    linarith only [mul_le_mul_of_nonneg_left yl (show 0 ≤ T by linarith only [Ana12.tlo]),Ana12.tlo]
  have n : 0 < Five.area b c p := by
    apply stable_area mb mc sb sc q
    dsimp [Five.area,a1,a2]
    linarith only [mul_le_mul_of_nonneg_left yu (show 0 ≤ T by linarith only [Ana12.tlo]),Ana12.tlo,abs_le.mp x]
  have o : 0 < Five.area c a p := by
    apply stable_area mc ma sc sa q
    dsimp [Five.area,a2,a0]
    linarith only [mul_le_mul_of_nonneg_left yu (show 0 ≤ T by linarith only [Ana12.tlo]),Ana12.tlo,abs_le.mp x]
  exact triangle cv a b c ha hb hc p (by linarith only [Support8.total a b c p,m,n,o]) m.le n.le o.le

theorem flat {h b : ℝ} (ph : 0<h) (pb : 0<b) (short : h+b ≤ 0.17)
    {Q : Solid} (m : dist Q (body h b) ≤ 0.00001) : Witness Q 1.008 := by
  let X : Space := !₂[1,0,0]
  let Y : Space := !₂[0,1,0]
  let Z : Space := !₂[0,0,1]
  have g (v) : shot X Y v = (v 0,v 1) := by simp [shot,X,Y,Shadow9.dot]
  have u : moved (shot X Y (Q 0)) a0 := by rw [g];exact ⟨component m 0 0,component m 0 1⟩
  have v : moved (shot X Y (Q 1)) a1 := by rw [g];exact ⟨component m 1 0,component m 1 1⟩
  have w : moved (shot X Y (Q 2)) a2 := by rw [g];exact ⟨component m 2 0,component m 2 1⟩
  refine ⟨X,Y,Y,Z,(-0.252,1.008*h-0.4995),?_,?_,?_⟩
  · simp only [Ortho2,X,Y,Five.triple];norm_num
  · simp only [Ortho2,Y,Z,Five.triple];norm_num
  intro i
  have a := abs_le.mp (component m i 1)
  have d := abs_le.mp (component m i 2)
  have windows : (-0.50001 ≤ Q i 1 ∧ Q i 1 ≤ 1.00001) ∧
      (-h-0.00001 ≤ Q i 2 ∧ Q i 2 ≤ b+0.00001) := by
    fin_cases i <;> norm_num [Shape13.body,Ana12.model,Ana12.A,Ana12.B,Ana12.C] at a d ⊢ <;>
      constructor <;> constructor <;> linarith only [a,d,ph,pb]
  apply rectangle (convex_convexHull ℝ _) (Five.corner 0) (Five.corner 1) (Five.corner 2) u v w
  all_goals norm_num [shot,Y,Z,Shadow9.dot,abs_le]
  all_goals first | linarith only [windows,short] | (constructor <;> linarith only [windows,short])

#print axioms flat
end Five.Tube14
