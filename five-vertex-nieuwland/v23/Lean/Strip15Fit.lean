import Passage14
/-! Project a pair of arbitrary skew segments. Fixed-weight convex
combinations form a parallelogram. Two spans in its inverse shear
coordinates suffice to cover the moving shadow. -/
noncomputable section
namespace Five.Strip15
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

lemma blend {S : Set Plane} (cv : Convex ℝ S) (x l D m u v α β : ℝ)
    (o : ((0,0):Plane) ∈ S) (r : ((1,0):Plane) ∈ S)
    (a : (x,l) ∈ S) (b : (x+m*D,l+D) ∈ S)
    (p : 0 < D) (pa : 0 < α) (pb : 0 < β) (e : α+β=1)
    (lu : 0 ≤ u) (hu : u ≤ α)
    (lv : 0 ≤ v) (hv : v ≤ β*D) :
    (β*x+u+m*v,β*l+v) ∈ S := by
  have seg {j k : Plane} (hj : j ∈ S) (hk : k ∈ S)
      (f : ℝ) (lf : 0 ≤ f) (hf : f ≤ 1) : (1-f) • j + f • k ∈ S :=
    cv hj hk (sub_nonneg.mpr hf) lf (by ring)
  have h := seg a b (v/(β*D)) (by positivity) ((div_le_one (by positivity : 0 < β*D)).mpr hv)
  have g := seg o r (u/α) (by positivity) ((div_le_one pa).mpr hu)
  have q := cv h g pb.le pa.le (by linarith)
  have eq : ((β*x+u+m*v,β*l+v) : Plane) =
      β • ((1-v/(β*D)) • ((x,l):Plane) + (v/(β*D)) • ((x+m*D,l+D):Plane)) +
      α • ((1-u/α) • ((0,0):Plane) + (u/α) • ((1,0):Plane)) := by
    apply Prod.ext
    · change β*x+u+m*v = β*((1-v/(β*D))*x+v/(β*D)*(x+m*D))+α*((1-u/α)*0+u/α*1)
      field_simp;ring
    · change β*l+v = β*((1-v/(β*D))*l+v/(β*D)*(l+D))+α*((1-u/α)*0+u/α*0)
      field_simp;ring
  rw [eq]
  exact q

theorem into (P : Solid) (a b c d : Space) (x l D m h k s : ℝ)
    (ph : Ortho2 a b) (pg : Ortho2 c d)
    (o : ((0,0):Plane) ∈ panel P a b) (r : ((1,0):Plane) ∈ panel P a b)
    (lo : (x,l) ∈ panel P a b) (hi : (x+m*D,l+D) ∈ panel P a b)
    (pos : 0 < D) (hp : 0 < h) (pk : 0<k) (ps : 0<s) (sm : s*(k+h) ≤ 1)
    (u : ∀ i j, (⟪c,P i⟫-m*⟪d,P i⟫)-(⟪c,P j⟫-m*⟪d,P j⟫) ≤ h)
    (v : ∀ i j, ⟪d,P i⟫-⟪d,P j⟫ ≤ k*D) :
    Witness P s := by
  let w := fun i => ⟪c,P i⟫-m*⟪d,P i⟫
  obtain ⟨i,_,yi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j,_,yj⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪d,P i⟫) Finset.univ_nonempty
  let α := 1-s*k
  let β := s*k
  have pa : 0 < α := by unfold α;linarith [mul_pos ps hp]
  have pb : 0 < β := by unfold β;positivity
  let t : Plane := (β*x-s*w i-m*s*⟪d,P j⟫,β*l-s*⟪d,P j⟫)
  refine ⟨a,b,c,d,t,ph,pg,?_⟩
  intro n
  have fit := blend (convex_convexHull ℝ _) x l D m (s*(w n-w i))
    (s*(⟪d,P n⟫-⟪d,P j⟫)) α β o r lo hi pos pa pb (by unfold α β;ring)
    (mul_nonneg ps.le (sub_nonneg.mpr (yi n (Finset.mem_univ _))))
    (by unfold α w;linarith only [mul_le_mul_of_nonneg_left (u n i) ps.le,sm])
    (mul_nonneg ps.le (sub_nonneg.mpr (yj n (Finset.mem_univ _))))
    (by unfold β; linarith only [mul_le_mul_of_nonneg_left (v n j) ps.le])
  have e : s • shot c d (P n)+t =
      (β*x+s*(w n-w i)+m*(s*(⟪d,P n⟫-⟪d,P j⟫)),β*l+s*(⟪d,P n⟫-⟪d,P j⟫)) := by
    ext <;> simp [t,w,shot] <;> ring
  rw [e]
  exact fit

#print axioms into
end Five.Strip15
