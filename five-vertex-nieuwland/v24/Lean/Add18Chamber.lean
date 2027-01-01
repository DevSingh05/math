import Add18Triple
/-! A quantitative obstruction independent of the host projection. -/
noncomputable section
namespace Five.Add18
open Tetra FourVertex Real Chord15 Tetra.Expansion Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5600000
set_option maxRecDepth 33000
variable {a h x y u p q v s : ℝ} {c d : Space}

structure Foot (x y u : ℝ) : Prop where
  xl : 0.4≤x
  xh : x≤0.6
  yl : 0.2≤y
  yh : y≤0.4
  ul : 0<u
  uh : u≤0.68

structure Chamber (a h x y u p q v : ℝ) : Prop where
  al : 0.498≤a
  ah : a≤0.5
  hl : 0.864≤h
  hh : (1-a)^2+h^2≤1
  low : Foot x y u
  up : Foot p q v

lemma abs_bound {a b : ℝ} (p : -b≤a) (q : a≤b) : a^2≤b^2 := by
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨p,q⟩) 2

lemma corner (m : Chamber a h x y u p q v) {b r t : ℝ}
    (g : Foot b r t) {z : ℝ} (eq : z^2=t^2) (i : Vertex) (k : i∈base) :
    dist (family a h x y u p q v i) (!₂[b,r,z]:Space) ≤ 1 := by
  have high : h≤0.8661 := by nlinarith only [m.hh,m.ah,sq_nonneg (a-0.5)]
  have b1 : b^2≤0.6^2 := abs_bound (by linarith only [g.xl]) g.xh
  have b2 : (1-b)^2≤0.6^2 := abs_bound (by linarith only [g.xh]) (by linarith only [g.xl])
  have b3 : (a-b)^2≤0.102^2 := abs_bound (by linarith only [m.al,g.xh]) (by linarith only [m.ah,g.xl])
  have h1 : r^2≤0.4^2 := abs_bound (by linarith only [g.yl]) g.yh
  have h2 : (h-r)^2≤0.6661^2 := abs_bound (by linarith only [m.hl,g.yh]) (by linarith only [high,g.yl])
  have z1 : z^2≤0.68^2 := eq.trans_le (pow_le_pow_left₀ g.ul.le g.uh 2)
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at k
  rcases k with rfl|rfl|rfl <;> norm_num [family,Real.dist_eq,sq_abs] <;>
    linarith only [b1,b2,b3,h1,h2,z1]

lemma small (m : Chamber a h x y u p q v) : broad (family a h x y u p q v) := by
  intro i f j
  by_cases k : j∈base
  · have r : a^2+h^2≤1 := by linarith only [m.ah,m.hh]
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at k f
    rcases k with rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl <;>
      norm_num [family,Real.dist_eq,sq_abs] <;> linarith only [r,m.hh]
  have t : j=3 ∨ j=4 := by fin_cases j <;> first | decide | exact False.elim (k (by decide))
  rcases t with rfl|rfl
  · exact corner m m.low (neg_sq u) i f
  exact corner m m.up rfl i f

theorem obstruction (m : Chamber a h x y u p q v) (ps : 1.007≤s)
    (f : fits (family a h x y u p q v) s c d) : 0.008 < sq c d vertical := by
  have bound := must_tilt (a:=a) (h:=h) (small m) f rfl rfl rfl
  have b : 0.9945 ≤ min 1 (min (a^2+h^2) ((1-a)^2+h^2)) := by
    have x := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.498) m.al 2
    have y := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.864) m.hl 2
    rw [le_min_iff,le_min_iff];split_ands <;> linarith only [x,y,m.ah]
  by_contra! k
  have t := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.007) ps 2)
    (show 0.992 ≤ 1-sq c d vertical by linarith only [k]) (by norm_num) (sq_nonneg _)
  have ub := mul_le_mul t b (by norm_num) (le_trans (by norm_num) t)
  linarith only [bound,ub]

#print axioms obstruction
end Five.Add18
