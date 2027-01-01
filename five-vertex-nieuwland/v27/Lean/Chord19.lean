import Lift19
/-! A single linear slice through a point of a finite hull always
contains a point on a vertex chord with no smaller objective. -/
noncomputable section
namespace Five.Chord19
open Tetra FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

def On (P : Solid) (X : Space) :=
  ∃ (i j : Vertex) (t : ℝ), 0≤t ∧ t≤1 ∧ X=(1-t) • P i+t • P j

lemma inside {P : Solid} {X : Space} (w : On P X) : X∈hull P := by
  obtain ⟨i,j,t,l,h,rfl⟩ := w
  exact (convex_convexHull ℝ (Set.range P))
    (subset_convexHull ℝ _ (Set.mem_range_self i))
    (subset_convexHull ℝ _ (Set.mem_range_self j))
    (sub_nonneg.mpr h) l (sub_add_cancel _ _)

private lemma affine (n A x y : Space) {a b : ℝ} (t : a+b=1) :
    ⟪n,a • x+b • y-A⟫=a*⟪n,x-A⟫+b*⟪n,y-A⟫ := by
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  linarith only [congrArg (fun r => r*⟪n,A⟫) t]

/-- The two functionals are compared in lexicographic order. -/
private lemma extreme {P : Solid} {A : Space} (h : A∈hull P) (n m : Space) :
    ∃ i, 0≤⟪n,P i-A⟫ ∧ (⟪n,P i-A⟫=0 → 0≤⟪m,P i-A⟫) := by
  let S : Set Space := {x | ⟪n,x-A⟫≤0 ∧ (⟪n,x-A⟫=0 → ⟪m,x-A⟫<0)}
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb ab
    rcases eq_or_lt_of_le ha with q|p
    · have t : b=1 := by linarith only [q,ab]
      simpa only [←q,t,zero_smul,one_smul,zero_add] using hy
    rcases eq_or_lt_of_le hb with q|r
    · have t : a=1 := by linarith only [q,ab]
      simpa only [←q,t,zero_smul,one_smul,add_zero] using hx
    obtain ⟨f,g⟩ := hx
    obtain ⟨u,v⟩ := hy
    change ⟪n,a • x+b • y-A⟫ ≤ 0 ∧ (⟪n,a • x+b • y-A⟫=0 → ⟪m,a • x+b • y-A⟫ < 0)
    rw [affine n A x y ab,affine m A x y ab]
    have ax := mul_nonpos_of_nonneg_of_nonpos ha f
    have by0 := mul_nonpos_of_nonneg_of_nonpos hb u
    refine ⟨add_nonpos ax by0,fun eq => ?_⟩
    have fx := (mul_eq_zero.mp (show a*⟪n,x-A⟫=0 by linarith only [eq,ax,by0])).resolve_left p.ne'
    have fy := (mul_eq_zero.mp (show b*⟪n,y-A⟫=0 by linarith only [eq,ax,by0])).resolve_left r.ne'
    exact add_neg (mul_neg_of_pos_of_neg p (g fx)) (mul_neg_of_pos_of_neg r (v fy))
  by_contra fail
  have all : Set.range P ⊆ S := by
    rintro _ ⟨i,rfl⟩
    constructor
    · exact le_of_not_gt (fun p => fail ⟨i,p.le,fun eq => False.elim (p.ne' eq)⟩)
    intro eq
    exact lt_of_not_ge (fun t => fail ⟨i,eq.ge,fun _ => t⟩)
  have z : A∈S := convexHull_min all cv h
  have t := z.2 (by simp)
  simp at t

theorem select {P : Solid} {A : Space} (h : A∈hull P) (n m : Space) :
    ∃ B, On P B ∧ ⟪n,B-A⟫=0 ∧ 0≤⟪m,B-A⟫ := by
  obtain ⟨k,f,g⟩ := extreme h n m
  rcases eq_or_lt_of_le f with eq|pos
  · exact ⟨P k,⟨k,k,0,le_rfl,zero_le_one,by simp⟩,eq.symm,g eq.symm⟩
  let F (i : Vertex) := ⟪n,P i-A⟫
  let G (i : Vertex) := ⟪m,P i-A⟫
  let T := Finset.univ.filter (fun i => 0<F i)
  have nt : T.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩⟩
  obtain ⟨i,hi,big⟩ := Finset.exists_max_image T (fun j => G j/F j) nt
  have pi : 0<F i := (Finset.mem_filter.mp hi).2
  let r := G i/F i
  let u := m-r • n
  have row (j : Vertex) : ⟪u,P j-A⟫=G j-r*F j := by
    rw [show u=m-r • n from rfl,inner_sub_left,real_inner_smul_left]
  have zero : ⟪u,P i-A⟫=0 := by
    rw [row,show r=G i/F i from rfl,div_mul_cancel₀ _ pi.ne',sub_self]
  obtain ⟨j,a,b⟩ := extreme h u (-n)
  have pj : F j≤0 := by
    by_contra! p
    have q : G j/F j≤r := big j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)
    have z : ⟪u,P j-A⟫=0 :=
      le_antisymm ((row j).trans_le (sub_nonpos.mpr ((div_le_iff₀ p).mp q))) a
    have w := b z
    rw [inner_neg_left] at w
    exact p.not_ge (neg_nonneg.mp w)
  have d := sub_pos.mpr (pj.trans_lt pi)
  let t := F i/(F i-F j)
  have low : 0≤t := (div_pos pi d).le
  have up : t≤1 := (div_le_one d).mpr (by linarith only [pj])
  let B := (1-t) • P i+t • P j
  have exactn : ⟪n,B-A⟫=0 := by
    unfold B
    rw [affine n A _ _ (sub_add_cancel _ _)]
    change (1-t)*F i + t*F j=0
    unfold t;field_simp;ring
  refine ⟨B,⟨i,j,t,low,up,rfl⟩,exactn,?_⟩
  have gain : 0≤⟪u,B-A⟫ := by
    unfold B
    rw [affine u A _ _ (sub_add_cancel _ _),zero,mul_zero,zero_add]
    exact mul_nonneg low a
  rwa [show u=m-r • n from rfl,inner_sub_left,real_inner_smul_left,exactn,mul_zero,sub_zero] at gain
#print axioms inside
#print axioms select
end Five.Chord19
