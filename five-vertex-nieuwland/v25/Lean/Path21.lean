import Tilt21
import Curve21
/-! In either equator coordinate the second and third support
values can each lose at most one squared half-width. In the pole
coordinates there is no interpolation loss. -/
noncomputable section
namespace Five.Curve21
open Tetra FourVertex Real Support21 Tilt21 Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {c f : Space} {k : ℝ}

def bill (f G B D : Space) := cost !₂[1,0,0] B D (-f) G (f-G)

lemma shape (c f : Space) (a h d e t : ℝ) :
    value c f a h d e t=bill f (a • f-h • c) !₂[a,h,0] !₂[d,e,t] := by
  have y : second a h c f=f-(a • f-h • c) := by unfold second;module
  unfold value first
  rw [y];rfl

lemma path (f G V B W D Z : Space) (p : 0≤k) (b : |⟪V,W⟫|≤k) (z : ⟪V,Z⟫=0) :
    control (k+k) (fun x => bill f (ray G V x) (ray B W x) (ray D Z x)) := by
  have w := peak_path (!₂[1,0,0]:Space) B W (-f) 0 (k:=0) (by simp) le_rfl
  have u := peak_path (!₂[1,0,0]:Space) B W G V (abs_le.mp b).1 p
  have n := peak_path (!₂[1,0,0]:Space) B W (f-G) (-V) (k:=k)
    (by rw [inner_neg_left];exact neg_le_neg (abs_le.mp b).2) p
  have r := (abs_path D Z (-f) 0 (by simp)).max
    ((abs_path D Z G V z).max (abs_path D Z (f-G) (-V) (by rw [inner_neg_left,z,neg_zero])))
  have l := ((w.add u).add n).add r
  have j (x) : ray (f-G) (-V) x=f-ray G V x := by unfold ray;module
  simp only [j,zero_add,add_zero,show ∀ x,ray (-f) 0 x= -f from fun x => by simp [ray]] at l
  exact l

lemma separate_d (a h : ℝ) (c f D Z : Space) :
    control 0 (fun x => bill f (a • f-h • c) !₂[a,h,0] (ray D Z x)) := by
  simpa only [ray,smul_zero,add_zero] using
    path f (a • f-h • c) 0 !₂[a,h,0] 0 D Z (k:=0) le_rfl (by simp) (by simp)

lemma unit_dot {g w : Space} (hg : ⟪g,g⟫=1) (hw : ⟪w,w⟫=1) : |⟪g,w⟫|≤1 := by
  have h : ‖g‖=1 := by rw [real_inner_self_eq_norm_sq] at hg;nlinarith [norm_nonneg g]
  have j : ‖w‖=1 := by rw [real_inner_self_eq_norm_sq] at hw;nlinarith [norm_nonneg w]
  simpa only [h,j,one_mul] using abs_real_inner_le_norm g w

lemma apex (o : Ortho2 c f) (h d e t : ℝ) :
    control 2 (fun a => value c f a h d e t) := by
  let B : Space := !₂[0,h,0]
  let U : Space := !₂[1,0,0]
  have p := path f (-(h • c)) f B U !₂[d,e,t] 0 (k:=1) zero_le_one
    (unit_dot o.2.1 (by rw [Five.triple];norm_num [U])) (by simp)
  have j (a : ℝ) : ray B U a = (!₂[a,h,0]:Space) := by
    ext i;fin_cases i <;> simp [ray,B,U]
  have m (a : ℝ) : ray (-(h • c)) f a=a • f-h • c := by unfold ray;abel
  simp only [j,m,show (1:ℝ)+1=2 by norm_num] at p
  simp only [ray,smul_zero,add_zero] at p
  simp only [shape]
  exact p

lemma altitude (o : Ortho2 c f) (a d e t : ℝ) :
    control 2 (fun h => value c f a h d e t) := by
  let B : Space := !₂[a,0,0]
  let U : Space := !₂[0,1,0]
  have p := path f (a • f) (-c) B U !₂[d,e,t] 0 (k:=1) zero_le_one
    (unit_dot (by rw [inner_neg_left,inner_neg_right,neg_neg];exact o.1)
      (by rw [Five.triple];norm_num [U])) (by simp)
  have j (h : ℝ) : ray B U h = (!₂[a,h,0]:Space) := by
    ext i;fin_cases i <;> simp [ray,B,U]
  have m (h : ℝ) : ray (a • f) (-c) h=a • f-h • c := by unfold ray;module
  simp only [j,m,show (1:ℝ)+1=2 by norm_num] at p
  simp only [ray,smul_zero,add_zero] at p
  simp only [shape]
  exact p

lemma pole_d (c f : Space) (a h e t : ℝ) :
    control 0 (fun d => value c f a h d e t) := by
  have k := separate_d a h c f !₂[0,e,t] !₂[1,0,0]
  have z (d : ℝ) : ray !₂[0,e,t] !₂[1,0,0] d = (!₂[d,e,t]:Space) := by
    ext i;fin_cases i <;> simp [ray]
  simp only [z] at k
  simp only [shape]
  exact k

lemma pole_e (c f : Space) (a h d t : ℝ) :
    control 0 (fun e => value c f a h d e t) := by
  have k := separate_d a h c f !₂[d,0,t] !₂[0,1,0]
  have z (e : ℝ) : ray !₂[d,0,t] !₂[0,1,0] e = (!₂[d,e,t]:Space) := by
    ext i;fin_cases i <;> simp [ray]
  simp only [z] at k
  simp only [shape]
  exact k

lemma pole_t (c f : Space) (a h d e : ℝ) :
    control 0 (fun t => value c f a h d e t) := by
  have k := separate_d a h c f !₂[d,e,0] !₂[0,0,1]
  have z (t : ℝ) : ray !₂[d,e,0] !₂[0,0,1] t = (!₂[d,e,t]:Space) := by
    ext i;fin_cases i <;> simp [ray]
  simp only [z] at k
  simp only [shape]
  exact k
#print axioms apex
#print axioms altitude
end Five.Curve21
