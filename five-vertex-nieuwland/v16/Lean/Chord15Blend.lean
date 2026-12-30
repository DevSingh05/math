import Passage14
/-! Packing a projection into the parallelogram obtained by taking
convex combinations of two projected segments. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4300000
set_option maxRecDepth 27000

lemma portion {S : Set Plane} (cv : Convex ℝ S) {A B : Plane} (a : A∈S) (b : B∈S)
    {r t : ℝ} (l : 0≤t) (h : t≤r) :
    ∃ w ∈ S, r • w = r • A + t • (B-A) := by
  rcases eq_or_lt_of_le (l.trans h) with z|p
  · have e : t=0 := by linarith
    exact ⟨A,a,by simp [e,←z]⟩
  have g : t/r ≤ 1 := (div_le_one p).mpr h
  refine ⟨_,cv a b (sub_nonneg.mpr g) (div_nonneg l p.le) (sub_add_cancel 1 (t/r)),?_⟩
  ext <;> simp <;> field_simp <;> ring

lemma blend {S : Set Plane} (cv : Convex ℝ S) {A B C E : Plane}
    (a : A∈S) (b : B∈S) (c : C∈S) (e : E∈S)
    {r t u : ℝ} (l : 0 ≤ t) (h : t ≤ r) (p : 0 ≤ u) (q : u ≤ 1-r) :
    r • A + t • (B-A) + ((1-r) • C + u • (E-C)) ∈ S := by
  obtain ⟨w,k,eq⟩ := portion cv a b l h
  obtain ⟨z,j,ez⟩ := portion cv c e p q
  rw [←eq,←ez]
  exact cv k j (l.trans h) (p.trans q) (add_sub_cancel _ _)

lemma budget {P : Solid} {c n u v : Space} (host : Ortho2 c n) (move : Ortho2 u v)
    (i j k l : Vertex) {L Z D r s : ℝ} (pos : 0<L) (pd : 0<D) (ps : 0<s)
    (ab : shot c n (P j)-shot c n (P i)=(L,Z))
    (de : shot c n (P l)-shot c n (P k)=(0,D))
    (wide : ∀ a b, s*(⟪u,P a⟫-⟪u,P b⟫) ≤ r*L)
    (high : ∀ a b, s*((L*⟪v,P a⟫-Z*⟪u,P a⟫)-(L*⟪v,P b⟫-Z*⟪u,P b⟫)) ≤ (1-r)*(L*D)) :
    Witness P s := by
  let X (a : Vertex) := ⟪u,P a⟫
  let Y (a : Vertex) := L*⟪v,P a⟫-Z*⟪u,P a⟫
  obtain ⟨m,_,xm⟩ := Finset.exists_min_image Finset.univ X Finset.univ_nonempty
  obtain ⟨w,_,yw⟩ := Finset.exists_min_image Finset.univ Y Finset.univ_nonempty
  let shift : Plane := r • shot c n (P i)+(1-r) • shot c n (P k)-
    (s*X m,s*(Y w+Z*X m)/L)
  refine ⟨c,n,u,v,shift,host,move,?_⟩
  intro a
  have t : 0 ≤ s*(X a-X m)/L := div_nonneg
    (mul_nonneg ps.le (sub_nonneg.mpr (xm a (Finset.mem_univ _)))) pos.le
  have y : 0 ≤ s*(Y a-Y w)/(L*D) := div_nonneg
    (mul_nonneg ps.le (sub_nonneg.mpr (yw a (Finset.mem_univ _)))) (by positivity)
  have z := blend (convex_convexHull ℝ _) (Five.corner (P:=P) (a:=c) (b:=n) i)
    (Five.corner j) (Five.corner k) (Five.corner l) t ((div_le_iff₀ pos).mpr (wide a m))
    y ((div_le_iff₀ (mul_pos pos pd)).mpr (high a w))
  rw [ab,de] at z
  have d : s • shot u v (P a) + shift =
      r • shot c n (P i) + (s*(X a-X m)/L) • ((L,Z):Plane) +
      ((1-r) • shot c n (P k) + (s*(Y a-Y w)/(L*D)) • ((0,D):Plane)) := by
    ext <;> simp [shift,X,Y,shot] <;> field_simp <;> ring
  rw [d];exact z
#print axioms budget
end Five.Chord15
