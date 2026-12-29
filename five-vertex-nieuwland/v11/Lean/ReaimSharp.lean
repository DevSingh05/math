import Reaim
/-! The positive test uses the very same host and horizontal direction
as the obstruction. Only the second row and the translation can vary. -/
noncomputable section
namespace Five.Reaim
open Tetra FourVertex Box7 Box7.Pack Atlas Cells Lift10 Diamond9
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

def placed (b : Bool) (s t r : ℝ) : Prop :=
  ∃ d : Plane, ∀ i, r • plug b s t i + d ∈ convexHull ℝ (Set.range (wall b))

lemma regain {b : Bool} {s t r : ℝ} (h : 1 ≤ r) (z : placed b s t r) : fits b s t := by
  obtain ⟨d,f⟩ := z
  have hr : 0 < r := by linarith
  have z0 : (0:Plane) ∈ convexHull ℝ (Set.range (wall b)) :=
    subset_convexHull ℝ _ ⟨0,by simp [wall,geom,data]⟩
  refine ⟨r⁻¹ • d, fun i => ?_⟩
  have p := (convex_convexHull ℝ _) (f i) z0 (inv_nonneg.mpr hr.le)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ h)) (by ring)
  rwa [smul_zero,add_zero,smul_add,inv_smul_smul₀ hr.ne'] at p

lemma contains (b : Bool) : Cam.region box31146 (grid N (sample b)) := by
  intro i
  have a : (box31146.lo i:ℝ) ≤ sample b i := by exact_mod_cast (inside b i).1
  have c : (sample b i:ℝ) ≤ box31146.hi i := by exact_mod_cast (inside b i).2
  norm_num [grid,N]
  constructor <;> linarith only [a,c]

lemma adapt (b : Bool) : ∃ s t, s^2+t^2=1 ∧ placed b s t (R:ℝ) := by
  let P := geom (grid N (sample b))
  have h := Cam.near_mem (contains b)
  have z := checked31146
  obtain ⟨a,u,w,f⟩ := deploy h z.2.1 z.2.2.1 z.2.2.2 (contains b)
  let k := (Real.sqrt (1+a^2))⁻¹
  have kp : 0 ≤ k ∧ k ≤ 1 := ⟨by unfold k;positivity,
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith))⟩
  have norm : (k*a)^2+k^2=1 := by
    rw [mul_pow,←mul_one (k^2)]
    unfold k
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨k*a,k,norm,(u,k*w),fun i => ?_⟩
  obtain ⟨l,r⟩ := base_points h view31146
  have j := compress (convex_convexHull ℝ _) l r (f i) (rangeX h z.1 (f i)) kp
  have eq : wall b = fun j => shot axis (tilt view31146) (P j) := by
    funext m
    simp [wall,shot,Shadow9.dot,axis,tilt,view31146,P]
  rw [eq]
  suffices m : (R:ℝ) • plug b (k*a) k i + (u,k*w) =
      (mappedX view31146 P i+u,k*Z view31146 P a w i) by rw [m];exact j
  ext <;> simp only [plug,mappedX,mappedY,view31146,Z,P,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> push_cast <;> ring

theorem separation :
    (∀ b, Meter.Full (geom (grid N (sample b))) ∧
      Passage5.Extreme (geom (grid N (sample b))) ∧
      ∃ s t, s^2+t^2=1 ∧ placed b s t (R:ℝ)) ∧
    ¬ ∃ s t, s^2+t^2=1 ∧ ∀ b, ∃ r, 1 ≤ r ∧ placed b s t r := by
  refine ⟨fun b => ⟨(positive (contains b)).1,extreme b,adapt b⟩,?_⟩
  rintro ⟨s,t,h,f⟩
  apply impossible h
  intro b
  obtain ⟨r,p,q⟩ := f b
  exact regain p q
#print axioms separation
end Five.Reaim
