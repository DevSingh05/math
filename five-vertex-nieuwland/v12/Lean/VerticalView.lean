import AngleAttempt
/-! Shortening toward the diameter stays inside the opening. -/
noncomputable section
namespace Five.Lift10
open Tetra FourVertex Tetra.Expansion Box7 Box7.Pack Atlas Cells CornerHull Diamond9
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def along (v : View) (s : ℝ) : Space := !₂[s,-(v.e:ℝ)*v.b,(v.e:ℝ)*v.a]

lemma ortho {v : View} {B : Box} (h : valid B v) (s : ℝ) :
    Ortho2 (first v) ((Real.sqrt (1+s^2))⁻¹ • along v s) := by
  have e : (v.a:ℝ)^2+(v.b:ℝ)^2=1 := by exact_mod_cast h.2.1
  have d : (v.e:ℝ)^2=1 := by exact_mod_cast h.2.2.1
  have n : ⟪along v s,along v s⟫ = 1+s^2 := by
    simp only [along,Five.triple]
    linarith only [e,congrArg (fun t => t*((v.a:ℝ)^2+(v.b:ℝ)^2)) d]
  refine ⟨(plug_ortho h).1,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,n,←mul_assoc,←sq,inv_pow,
      Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  rw [real_inner_smul_right]
  simp only [first,along,Five.triple]
  ring

lemma compress {S : Set Plane} (c : Convex ℝ S)
    (o : ((0,0):Plane) ∈ S) (a : ((1,0):Plane) ∈ S)
    {x y t : ℝ} (m : (x,y) ∈ S) (b : 0 ≤ x ∧ x ≤ 1) (k : 0 ≤ t ∧ t ≤ 1) :
    (x,t*y) ∈ S := by
  have base : (x,0) ∈ S := by
    have g := c o a (sub_nonneg.mpr b.2) b.1 (by ring)
    simpa [Prod.smul_mk,Prod.mk_add_mk] using g
  have g := c base m (sub_nonneg.mpr k.2) k.1 (by ring)
  convert g using 1
  ext <;> simp
  ring

lemma proj (v : View) (s : ℝ) (P : Solid) (i : Vertex) :
    (R:ℝ) • shot (first v) (along v s) (P i) =
    (mappedX v P i,mappedY v P i + (R:ℝ)*s*P i 0) := by
  have h : P i = !₂[P i 0,P i 1,P i 2] := by ext j;fin_cases j <;>rfl
  unfold shot
  conv_lhs => rw [h]
  simp only [first,along,Five.triple,mappedX,mappedY]
  ext <;> simp; ring

def boxX (B : Box) : Prop :=
  ∀ i, 0 ≤ gridQ N B.lo i 0 ∧ gridQ N B.hi i 0 ≤ 1

lemma rangeX {B : Box} {P : Solid} {v : View} {x y : ℝ}
    (h : Enclosed N B P) (b : boxX B) (z : (x,y) ∈ panel P axis (tilt v)) :
    0 ≤ x ∧ x ≤ 1 := by
  let f := LinearMap.fst ℝ ℝ ℝ
  have sub : panel P axis (tilt v) ⊆ {q | 0 ≤ f q} ∩ {q | f q ≤ 1} := by
    apply convexHull_min _ ((convex_halfSpace_ge f.isLinear _).inter (convex_halfSpace_le f.isLinear _))
    rintro _ ⟨i,rfl⟩
    have e : f (shot axis (tilt v) (P i)) = P i 0 := by
      change ⟪axis,P i⟫ = _
      rw [Shadow9.dot];simp [axis]
    change 0 ≤ f (shot axis (tilt v) (P i)) ∧ f (shot axis (tilt v) (P i)) ≤ 1
    rw [e]
    exact ⟨(Rat.cast_nonneg.mpr (b i).1).trans (h i 0).1,
      (h i 0).2.trans (by rw [←Rat.cast_one (α:=ℝ)];exact Rat.cast_le.mpr (b i).2)⟩
  exact sub z

theorem view {B : Box} {P : Solid} {v : View} (h : Enclosed N B P)
    (b : boxX B) (a : valid B v) (s t w : ℝ)
    (m : ∀ i, (mappedX v P i+t,mappedY v P i+(R:ℝ)*s*P i 0+w) ∈ panel P axis (tilt v)) :
    Witness P (R:ℝ) := by
  let k := (Real.sqrt (1+s^2))⁻¹
  have e : 0 ≤ k ∧ k ≤ 1 := ⟨by unfold k;positivity,
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith))⟩
  obtain ⟨u,r⟩ := base_points h v
  refine ⟨_,_,_,_,(t,k*w),host_ortho a,ortho a s,fun i => ?_⟩
  have z := compress (convex_convexHull ℝ _) u r (m i) (rangeX h b (m i)) e
  have j := congrArg Prod.fst (proj v s P i)
  have l := congrArg Prod.snd (proj v s P i)
  suffices eq : (R:ℝ) • shot (first v) (k • along v s) (P i) + (t,k*w) =
      (mappedX v P i+t,k*(mappedY v P i+(R:ℝ)*s*P i 0+w)) by rw [← eq] at z; exact z
  ext
  · exact congrArg (·+t) j
  · change (R:ℝ)*⟪k • along v s,P i⟫ + k*w = _
    change (R:ℝ)*⟪along v s,P i⟫ = _ at l
    rw [real_inner_smul_left]
    dsimp only at l ⊢
    linear_combination k*l
#print axioms view
end Five.Lift10
