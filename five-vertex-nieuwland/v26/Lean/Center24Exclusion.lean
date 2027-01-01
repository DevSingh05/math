import Center24Mix
/-! The moving frame always contains a horizontal unit vector.
It gives an unshortened reading of the moving equator, contradicting
the upper bound on weighted spread at scale 1.007. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Oblique14 Tetra.Expansion
open Center23 (unit normal projected)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {P : Solid} {A B C D : Space} {s : ℝ} {t : Plane} {W : Table}
variable {a h x y u p q v : ℝ}

lemma compare (r : ∀ i, Row W i) (g : Reads W P A B C D s t) (z : Plane) :
    let V := score P C D z
    let H := score P A B z
    s^2 * Q (V 0) (V 1) (V 2) ≤ 1.0135*Q (H 0) (H 1) (H 2) := by
  intro V H
  let R := fun i => blend (W.w i) (H 0) (H 1) (H 2)
  have f (i : Vertex) : R i=s*V i +pay z t := (g z i).symm
  have eq : s^2 * Q (V 0) (V 1) (V 2)=Q (R 0) (R 1) (R 2) := by
    rw [f,f,f];unfold Q;ring
  exact eq.trans_le (mix r _ _ _)

theorem equatorial (m : Near a h x y u p q v)
    (fit : projected (family a h x y u p q v) 0 1 2 s) : s<1.007 := by
  by_contra! large
  obtain ⟨A,B,C,D,ab,cd,zfit⟩ := fit
  obtain ⟨t,W,read⟩ := table zfit
  obtain ⟨z,b,e⟩ := Center23.perp (C 2) (D 2)
  have y2 : (z.1 • C+z.2 • D) 2 = 0 := by simpa using e
  have lo := (energy m (normal cd b) 0).1
  rw [y2] at lo
  simp only [dir,add_zero] at lo
  have eq : 0.7498≤Q (score (family a h x y u p q v) C D z 0)
      (score (family a h x y u p q v) C D z 1) (score (family a h x y u p q v) C D z 2) := by
    simpa only [score,Center23.linear,mul_zero,sub_zero,mul_one] using lo
  have cap := compare (row m ab cd read large) read z
  have g := upper m ab b
  have low := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.007) large 2)
    eq (by norm_num) (sq_nonneg s)
  linarith only [low,cap,g]
#print axioms equatorial
end Five.Center24
