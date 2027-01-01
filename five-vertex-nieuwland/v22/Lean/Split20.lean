import AxisFree20
/-! Recover the affine map of the first four lifted vertices.
For zero resultant the fifth image follows from the same dependence. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 39000

variable {P W : Solid} {w : Radon5.Data} {a h x y u p q v : ℝ}

def coeff (a h x y u : ℝ) (Z : Space) : Fin 3 → ℝ :=
  let r := -(Z 2)/u
  let t := (Z 1-r*y)/h
  ![Z 0-t*a-r*x,t,r]

def realize (D : Fin 3 → Space) (z : Fin 3 → ℝ) :=
  z 0 • D 0 + z 1 • D 1 + z 2 • D 2

lemma basis (ph : 0<h) (pu : 0<u) (p q v : ℝ) (Z : Space) :
    let P := family a h x y u p q v
    Z=realize ![P 1,P 2,P 3] (coeff a h x y u Z) := by
  dsimp only
  ext i
  fin_cases i <;> simp [family,realize,coeff] <;> field_simp <;> ring

def interpolate (a h x y u : ℝ) (W : Solid) : End3 where
  toFun Z := realize ![W 1-W 0,W 2-W 0,W 3-W 0] (coeff a h x y u Z)
  map_add' A B := by
    simp [realize,coeff,div_eq_mul_inv];module
  map_smul' r A := by
    simp [realize,coeff,div_eq_mul_inv];module

lemma zero_point : family a h x y u p q v 0=0 := by
  ext i;fin_cases i <;> rfl

lemma first_four (ph : 0<h) (pu : 0<u) (p q v : ℝ) (i : Vertex) (hi : i≠4) :
    interpolate a h x y u W (family a h x y u p q v i)+W 0 = W i := by
  fin_cases i <;> first | exact False.elim (hi rfl) | simp [interpolate,coeff,realize,family,ph.ne',pu.ne']

lemma fifth (ph : 0<h) (pu : 0<u) (g : Radon5.Relation (family a h x y u p q v) w) :
    w 4 ≠ 0 := by
  intro e
  have l := g.disp
  rw [Fin.sum_univ_five] at l
  have z : w 3*(-u)=0 := by simpa [family,e] using congrArg (fun t : Space => t 2) l
  have j := (mul_eq_zero.mp z).resolve_right (neg_ne_zero.mpr pu.ne')
  have r : w 2*h=0 := by simpa [family,e,j] using congrArg (fun t : Space => t 1) l
  have k := (mul_eq_zero.mp r).resolve_right ph.ne'
  have b : w 1=0 := by simpa [family,e,j,k] using congrArg (fun t : Space => t 0) l
  have c : w 0=0 := by simpa [Fin.sum_univ_five,e,j,k,b] using g.mass
  have m := g.norm
  simp [Fin.sum_univ_five,e,j,k,b,c] at m

lemma residual (g : Radon5.Relation P w) (M : End3) (z : Space) :
    result w (fun i => M (P i)+z)=0 := by
  have e := congrArg M g.disp
  simp only [map_sum,map_smul,map_zero] at e
  simp only [result,smul_add,Finset.sum_add_distrib,e,←Finset.sum_smul,g.mass,zero_smul,add_zero]

theorem affine (ph : 0<h) (pu : 0<u) (g : Radon5.Relation (family a h x y u p q v) w)
    (k : result w W=0) (i : Vertex) :
    interpolate a h x y u W (family a h x y u p q v i)+W 0 = W i := by
  by_cases e : i=4
  · subst i
    have m := (residual g (interpolate a h x y u W) (W 0)).trans k.symm
    simp only [result,Fin.sum_univ_five, first_four (a:=a) (x:=x) (y:=y) (W:=W)
      ph pu p q v 0 (by decide),first_four (a:=a) (x:=x) (y:=y) (W:=W) ph pu p q v 1 (by decide),
      first_four (a:=a) (x:=x) (y:=y) (W:=W) ph pu p q v 2 (by decide),
      first_four (a:=a) (x:=x) (y:=y) (W:=W) ph pu p q v 3 (by decide)] at m
    exact smul_right_injective _ (fifth ph pu g) (add_left_cancel m)
  exact first_four ph pu p q v i e
#print axioms affine
#print axioms basis
end Five.Lift20
