import SwivelMetric
import SwivelSpectral
noncomputable section
namespace Five.Swivel
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
attribute [local irreducible] target

variable {P : Solid} {I : Finset Vertex} {c w z : Space} {a b m γ L H : ℝ}
theorem expanding (r : Regular P I c a b m) (p : Chord P I a b m γ w z L H)
    (x y : ℝ) (h : x≠0 ∨ y≠0) :
    (target m)^2 * ‖x • X a b + y • V a b‖^2 <
      ‖cap a b m γ L H w (x • X a b + y • V a b)‖^2 := by
  have k : 0 < norm2 a b := lt_of_lt_of_le
    (div_pos (sq_pos_of_pos r.mpositive) (by norm_num)) r.big
  let A := lift a b x y
  let B := cap a b m γ L H w A
  obtain ⟨u,v⟩ := output r p x y
  have q := spectral r p (first a b x) (second a b y) (nz k h)
  generalize (target m)^2 = T at q ⊢
  rw [←u,←v,←cost] at q
  have tot := q.trans_le (mul_le_mul_of_nonneg_left (energy a b B) (by positivity))
  apply lt_of_mul_lt_mul_left _
    (show 0 ≤ norm2 a b * (1+norm2 a b) by positivity)
  change norm2 a b * (1+norm2 a b) * (T * ‖A‖^2) <
      norm2 a b * (1+norm2 a b) * ‖B‖^2
  linarith only [tot]

lemma shot_hull (P : Solid) (a b v : Space) (hv : v ∈ hull P) :
    shot a b v ∈ panel P a b := by
  let q : Space →ₗ[ℝ] Plane := (innerₗ Space a).prod (innerₗ Space b)
  have h : q v ∈ q '' convexHull ℝ (Set.range P) := ⟨v,hv,rfl⟩
  rw [LinearMap.image_convexHull,←Set.range_comp] at h
  exact h

theorem via_frames {P : Solid} (full : Meter.Full P) (M : End3)
    (z u v : Space) (mem : ∀ i, M (P i)+z ∈ hull P) (k : ℝ) (hk : 0 < k)
    (dip : ∀ x y : ℝ, (x≠0 ∨ y≠0) →
      k * ‖x • u + y • v‖^2 < ‖M (x • u + y • v)‖^2) :
    √k < number (hull P) := by
  obtain ⟨s,a,b,f,g,lt,h,p,q,r⟩ := frames M u v k hk dip
  apply lt_of_lt_of_le lt
  apply lower full ((sqrt_pos.mpr hk).trans lt)
  refine ⟨a,b,f,g,shot a b z,h,p,?_⟩
  intro i
  have e : s • shot f g (P i) + shot a b z = shot a b (M (P i)+z) := by
    ext <;> simp only [shot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,inner_add_right,q,r]
  rw [e]
  exact shot_hull P _ _ _ (mem i)

theorem regular_gain (f : Meter.Full P) (r : Regular P I c a b m) :
    target m < number (hull P) := by
  obtain ⟨γ,w,z,L,H,p⟩ := chooseChord r
  have d := via_frames f _ _ _ _ (on_all r p) _ (sq_pos_of_pos (tpos m)) (expanding r p)
  rw [Real.sqrt_sq (tpos m).le] at d
  exact d

#print axioms regular_gain
end Five.Swivel
