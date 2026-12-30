import Passage14
/-! Select the collapsed edge by the two heights and two lateral radii.
Only two of the three host views are needed. -/
noncomputable section
namespace Five.Drift15
open Tetra FourVertex Offset14
open Ana12 (T t_sq)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

variable {x y u v h b a c : ℝ}

lemma two (pa : 0 ≤ a) (pc : 0 ≤ c) (px : 0 ≤ x) (py : a/2 ≤ y)
    (z : x^2+y^2=a^2) (oth : u^2+v^2 ≤ c^2) :
    ∃ d e, level d e ∧ d*x-e*y ≤ F x y a ∧ d*u+e*v ≤ c/2 := by
  have x1 : x ≤ 0.867*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [z,sq_nonneg a,pow_le_pow_left₀ (by linarith : 0 ≤ a/2) py 2]
  have yp : 0≤y := by linarith
  have N : (w-j)^2+(r+k)^2=1 := by unfold j k r w;linarith only [t_sq]
  have sum : (w-j)*u+(r+k)*v ≤ c := by
    apply le_of_sq_le_sq _ pc
    linarith only [sq_nonneg ((w-j)*v-(r+k)*u),oth,congrArg (fun t : ℝ => t*(u^2+v^2)) N]
  rcases le_total (w*u+r*v) (c/2) with t|t
  · refine ⟨w,r,.inl ⟨rfl,rfl⟩,?_,t⟩
    unfold F w r
    linarith only [x1,py,pa]
  refine ⟨-j,k,.inr (.inr ⟨rfl,rfl⟩),?_,by linarith only [sum,t]⟩
  have lj : 0.9 ≤ j := by unfold j w r;linarith only [Ana12.tlo]
  have lk : -0.35 ≤ k := by unfold k w r;linarith only [Ana12.tlo]
  unfold F
  linarith only [mul_le_mul_of_nonneg_right lj px,mul_le_mul_of_nonneg_right lk yp,px,py,pa]

theorem span_bounds (l : 1.095 ≤ h) (p : h ≤ 1.118)
    (y0 : 0 ≤ y) (y1 : y ≤ 0.055) :
    0.49 ≤ m+P h y ∧ m+P h y ≤ 0.54 := by
  obtain ⟨w0,_,eq⟩ := range l p y0 y1
  have w : 0<W h y := by linarith
  have hp : 0<h := by linarith
  have l1 : 0.719*W h y ≤ h := by
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow,eq]
    nlinarith only [pow_le_pow_left₀ (by norm_num) l 2,
      pow_le_pow_left₀ (by linarith : 0≤1+y) (by linarith : 1+y≤1.055) 2]
  have l2 : h ≤ 0.75*W h y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,eq]
    nlinarith only [pow_le_pow_left₀ hp.le p 2,y0,sq_nonneg y]
  unfold m P Offset14.r s
  constructor <;> field_simp <;> linarith only [l1,l2,w]

def Room (a h : ℝ) := h ≤ 1.11759 ∨ 0.00002 ≤ a
lemma seed (l : 1.095 ≤ h) (u : h ≤ 1.11774) (p : 0 ≤ a) (q : Room a h) :
    m*Z ≤ h*(m+P h 0)+0.02*a := by
  rcases q with t|t
  · have ok : good 1.11759 0 := by unfold good;decide +kernel
    have pos : 0<W h 0 := by unfold W;positivity
    have hi : T ≤ 1.732050808 := by apply Real.sqrt_le_iff.mpr;norm_num
    unfold good at ok
    have g := Shape13.certify ok (x:=h) ⟨(by norm_num at l ⊢;exact l),(by norm_num at t ⊢;exact t)⟩
    rw [←show W h 0 = Real.sqrt (1+h^2) by simp [W,add_comm]] at g
    unfold Shape13.atR Offset14.R Offset14.S Offset14.M at g
    push_cast at g
    unfold P m Offset14.r s Z
    unfold s
    field_simp
    linarith only [g,mul_nonneg p pos.le,mul_le_mul_of_nonneg_right hi pos.le]
  exact base l (by linarith) p (.inr (.inl ⟨u,t⟩))

#print axioms seed
#print axioms two
#print axioms span_bounds
end Five.Drift15
