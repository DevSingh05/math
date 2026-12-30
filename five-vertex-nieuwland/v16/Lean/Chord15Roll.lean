import Chord15
/-! The two widths of the unit equilateral triangle in an arbitrary
orthogonal frame. Their sum is minimized along an edge. -/
noncomputable section
namespace Five.Chord15.Roll
open Tetra FourVertex Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 27000
variable {a b x y : ℝ}

def W (x y : ℝ) := max x (x/2+R*y)
lemma half : 1/2 ≤ R := by nlinarith only [rsq,rpos]
lemma wide (px : 0≤x) (py : 0≤y) (eq : x^2+y^2=1) : R ≤ W x y := by
  rcases le_total R x with k|k
  · exact k.trans (le_max_left _ _)
  have yl : 1/2 ≤ y := by nlinarith only [rsq,py,eq,k,px]
  have l : R*x≤(1+y)/2 := by nlinarith only [rsq,mul_le_mul_of_nonneg_left k rpos.le,yl]
  apply le_trans _ (le_max_right _ _)
  apply le_of_mul_le_mul_right _ (show 0<1+y by linarith)
  linarith only [mul_le_mul_of_nonneg_right l px,congrArg (fun z => R*z) eq]

lemma joint (px : 0≤x) (py : 0≤y) (eq : x^2+y^2=1) (ord : y≤x) :
    1+R ≤ W x y + W y x := by
  rcases le_total y (1/2) with k|k
  · have b : R≤x := by nlinarith only [rsq,py,eq,k,px]
    have c : (1+R)*y≤(1+x)/2 := by
      linarith only [mul_le_mul_of_nonneg_left k (show 0≤1+R by linarith only [rpos]),b]
    apply le_trans _ (add_le_add (le_max_left _ _) (le_max_right _ _))
    apply le_of_mul_le_mul_right _ (show 0<1+x by linarith)
    linarith only [mul_le_mul_of_nonneg_right c py,congrArg (fun z => (1+R)*z) eq]
  have g : R+1/2≤x+y := by
    apply le_of_mul_le_mul_left _ (show 0<x+R by linarith only [px,rpos])
    linarith only [rsq,eq,mul_nonneg (sub_nonneg.mpr k)
      (show 0≤x+R-(y+1/2) by linarith only [ord,half])]
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  linarith only [mul_le_mul_of_nonneg_left g (show 0≤R+1/2 by linarith only [rpos]),rsq]

lemma total (eq : a^2+b^2=1) :
    1+R ≤ W |a| |b|+W |b| |a| := by
  rcases le_total |b| |a| with k|k
  · exact joint (abs_nonneg _) (abs_nonneg _) (by rw [sq_abs,sq_abs,eq]) k
  rw [add_comm (W _ _)]
  exact joint (abs_nonneg _) (abs_nonneg _) (by rw [sq_abs,sq_abs,add_comm,eq]) k

/-- Coordinates of the three projected vertices in one row, with translation. -/
def interval (a b s t r : ℝ) :=
    (0≤t ∧ t≤r) ∧ (0≤s*a+t ∧ s*a+t≤r) ∧
    (0≤s*(a/2+b*R)+t ∧ s*(a/2+b*R)+t≤r)

lemma bill {s t r : ℝ} (p : 0≤s) (h : interval a b s t r) :
    s * W |a| |b| ≤ r := by
  rw [W,mul_max_of_nonneg _ _ p,max_le_iff]
  unfold interval at h
  constructor
  · rw [←abs_of_nonneg p,←abs_mul,abs_le]
    constructor <;> linarith only [h]
  rcases le_total 0 a with l|l <;> rcases le_total 0 b with m|m
  · rw [abs_of_nonneg l,abs_of_nonneg m];linarith only [h]
  · rw [abs_of_nonneg l,abs_of_nonpos m];linarith only [h]
  · rw [abs_of_nonpos l,abs_of_nonneg m];linarith only [h]
  rw [abs_of_nonpos l,abs_of_nonpos m];linarith only [h]
#print axioms total
#print axioms bill
end Five.Chord15.Roll
