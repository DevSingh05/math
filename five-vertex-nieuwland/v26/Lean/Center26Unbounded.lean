import Center26Board
import Center26Far
import Center26C0
/-! Join the finite atlas to the arbitrarily tall regime and cover the
transition with a shorter second pole. -/
noncomputable section
namespace Five.Center26
open Tetra FourVertex Oblique14 Box7
set_option maxHeartbeats 6100000
set_option maxRecDepth 38000
variable {a h x y u p q v : ℝ}

lemma sw (a h x y p q : ℝ) : width a h p q x y = width a h x y p q := by
  unfold width
  simp only [max_left_comm,max_comm]

theorem tall (cap : h≤0.866025404) (close : width a h x y p q≤0.00001)
    (pu : 0<u) (pv : 0<v) (hi : 0.645366≤max u v) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  rcases le_total (max u v) 0.95 with g|g
  · exact area cap (by norm_num;linarith only [close])
      (by norm_num;linarith only [hi]) (by norm_num;linarith only [g]) pu pv
  rcases le_total u v with f|f
  · rw [max_eq_right f] at g
    exact beyond cap close pu f g
  rw [max_eq_left f] at g
  rw [←change_poles]
  exact beyond cap (by rwa [sw]) pv f g

lemma transition (cap : h≤0.866025404) (close : width a h x y p q≤0.00001)
    (pu : 0<u) (pv : 0<v) (hi : 0.645275≤v) (top : v≤0.645366) (low : u≤0.645141) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  rcases le_total u 0.6 with f|f
  · exact short cap (by linarith only [close]) pu pv f (by linarith only [top])
  have wing : Band 645275 645366 600000 645141 10 :=
    join (join testC0 testC1) (join testC2 (join testC3 testC4))
  exact wing cap (by norm_num;linarith only [close])
    (by norm_num;linarith only [hi]) (by norm_num;linarith only [top])
    (by norm_num;linarith only [f]) (by norm_num;linarith only [low])

lemma central (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1)
    (close : width a h x y p q≤0.00001)
    (lo : 0.645141≤min u v) (hi : max u v≤0.645366) : rigid (family a h x y u p q v) := by
  simp only [width,max_le_iff,abs_le] at close
  rw [le_min_iff] at lo
  rw [max_le_iff] at hi
  have g : Passage17.dev x y u p q v ≤ 0.000113 := by
    simp only [Passage17.dev,Trial16.deviation,max_le_iff,abs_le]
    split_ands <;>linarith only [close,lo,hi]
  exact (Center22.graphic l r (by linarith only [close]) (g.trans (Center22.floor h))).2

lemma altitude (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1) : h≤0.866025404 := by
  by_contra! g
  linarith only [l,r,sq_nonneg (a-1/2),
    pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.866025404) g.le 2]

theorem upper_all (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1)
    (close : width a h x y p q≤0.00001) (pu : 0<u) (pv : 0<v)
    (hi : 0.645275≤max u v) : rigid (family a h x y u p q v) := by
  have cap := altitude l r
  suffices g : 1.00722384 ≤ number (hull (family a h x y u p q v)) ∨
      rigid (family a h x y u p q v) by
    rcases g with s|s
    · exact Shape13.trivial_rigid (by linarith only [s,Origin.scale_interval.2])
    exact s
  rcases le_total 0.645366 (max u v) with top|top
  · exact .inl (tall cap close pu pv top)
  rcases le_total 0.645141 (min u v) with low|low
  · exact .inr (central l r close low top)
  left
  rcases le_total u v with f|f
  · rw [max_eq_right f] at hi top
    rw [min_eq_left f] at low
    exact transition cap close pu pv hi top low
  rw [max_eq_left f] at hi top
  rw [min_eq_right f] at low
  rw [←change_poles]
  exact transition cap (by rwa [sw]) pv pu hi top low
#print axioms tall
#print axioms upper_all
end Five.Center26
