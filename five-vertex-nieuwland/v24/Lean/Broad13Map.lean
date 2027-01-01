import Broad13Choose
/-! Use only the chord endpoints in the affine contraction.
There is no reserve weight at an interior point. -/
noncomputable section
namespace Five.Wide13
open Tetra FourVertex Tetra.Expansion Metric Real
open Swivel (G X Y V norm2 longitudinal along axis base_member slack hull3
  first second lift cost coord_x coord_y energy nz flatten)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def step (a b γ H : ℝ) := (0.49 * γ * slack a b) / H
def moved (a b γ H L : ℝ) := step a b γ H * (L-γ*H)

variable {P : Solid} {A : Finset Vertex} {c w z : Space} {a b m γ L H : ℝ}

theorem controls (r : Regular P A c a b m) (p : Chord P A a b m γ w z L H) :
    step a b γ H * H = 0.49*γ*slack a b ∧
    0 < step a b γ H ∧ step a b γ H*L ≤ 0.49*slack a b ∧
    0 ≤ moved a b γ H L ∧ moved a b γ H L ≤ 1 ∧
    γ^2 * slack a b=(m/15)^2 := by
  have g : 0 < γ*H := by
    rw [p.gain]
    exact mul_pos (rpos r) ((mul_pos (rpos r) p.len).trans_le p.transverse)
  have gn : H≠0 := right_ne_zero_of_mul g.ne'
  have kp := kpos r
  have sl : 0 < slack a b := div_pos kp (by positivity)
  have u : slack a b ≤ 1 := (div_le_one (by positivity : 0<1+norm2 a b)).mpr (by linarith)
  have t : step a b γ H*H = 0.49*γ*slack a b := div_mul_cancel₀ _ gn
  have tp : 0 < step a b γ H := by
    apply pos_of_mul_pos_left _ (sq_nonneg H)
    rw [sq,←mul_assoc,t]
    linarith only [mul_pos g sl]
  have eql : γ^2*slack a b=(m/15)^2 := by rw [←sq_abs γ,p.tilt,balance r]
  have small : step a b γ H*L ≤ 0.49*slack a b := by
    have t1 := mul_le_mul_of_nonneg_left p.transverse (rpos r).le
    rw [←p.gain] at t1
    have t2 := mul_le_mul_of_nonneg_left t1 tp.le
    have gp := sq_pos_of_ne_zero (left_ne_zero_of_mul g.ne')
    apply le_of_mul_le_mul_left _ gp
    rw [←p.tilt] at t2
    rw [←mul_assoc |γ| |γ| L,←sq,sq_abs] at t2
    linarith only [t2,congrArg (fun x => γ*x) t]
  obtain ⟨i,h⟩ := r.nonempty
  have l := (p.projection i h).1.trans (p.projection i h).2
  refine ⟨t,tp,small,mul_nonneg tp.le l,?_,eql⟩
  unfold moved
  linarith only [mul_pos tp g,u,small]

def raw (a b γ L H : ℝ) (w : Space) : End3 :=
  (1-moved a b γ H L) • LinearMap.id +
    step a b γ H • (longitudinal a b γ).smulRight w
def cap (a b γ L H : ℝ) (w : Space) : End3 :=
  let f := raw a b γ L H w
  f - (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).toLinearMap.smulRight (f (G a b))
def offset (a b γ L H : ℝ) (w z : Space) : Space :=
  moved a b γ H L • z - (step a b γ H * longitudinal a b γ z) • w

lemma at_G : cap a b γ L H w (G a b) = 0 := by
  change raw a b γ L H w (G a b) - (1:ℝ) • raw a b γ L H w (G a b) = _
  rw [one_smul,sub_self]

lemma formula (t : Space) :
    cap a b γ L H w t = (1-moved a b γ H L) • flatten a b t +
      (step a b γ H * longitudinal a b γ (flatten a b t)) • w := by
  have eq : cap a b γ L H w t = raw a b γ L H w (flatten a b t) := by
    rw [flatten,map_sub,map_smul];rfl
  rw [eq];simp [raw,smul_smul]

theorem active (r : Regular P A c a b m) (p : Chord P A a b m γ w z L H)
    {i : Vertex} (hi : i ∈ A) :
    cap a b γ L H w (P i) + offset a b γ L H w z ∈ hull P := by
  obtain ⟨_,t,_,_,mu,_⟩ := controls r p
  have d := p.projection i hi
  have l : step a b γ H*longitudinal a b γ (P i-z) ≤ moved a b γ H L :=
    mul_le_mul_of_nonneg_left d.2 t.le
  have q := hull3 (base_member P i) p.high p.low p.low
    (sub_nonneg.mpr mu) (mul_nonneg t.le d.1) l (le_refl (0:ℝ)) (by ring)
  rw [add_sub_cancel_left,map_sub,mul_sub,sub_smul _ _ w,zero_smul,add_zero] at q
  rw [formula,flatten,r.close i hi,zero_smul,sub_zero,offset]
  convert q using 1
  abel

theorem on_all (r : Regular P A c a b m) (p : Chord P A a b m γ w z L H)
    (i : Vertex) :
    cap a b γ L H w (P i) + offset a b γ L H w z ∈ hull P := by
  by_contra ne
  obtain ⟨l,t,u,h⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range P)) ((Set.finite_range P).isCompact_convexHull ℝ).isClosed ne
  let R := cap a b γ L H w
  let y := offset a b γ L H w z
  have g : (l.toLinearMap.comp R) (G a b) = 0 := by
    change l (R _) = _
    rw [show R = _ from rfl,at_G,map_zero]
  have bound : ∀ j ∈ A, (l.toLinearMap.comp R) (P j) ≤ t - l y := by
    intro j hj
    have e : l (R (P j)+y) < t := u _ (active r p hj)
    rw [map_add] at e
    exact le_sub_iff_add_le.mpr e.le
  have f : l (R (P i)) ≤ t-l y := vanish r _ g bound _ (base_member P i)
  change t < l (R (P i)+y) at h
  rw [map_add] at h
  linarith only [h,f]
#print axioms on_all
end Five.Wide13
