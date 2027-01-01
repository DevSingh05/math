import Free23
/-! All full-dimensional host shadows can be put in triangle coordinates.
Only the two planar coordinate systems change. A projected vertex may
lie inside the other four and two projected vertices may coincide. -/
noncomputable section
namespace Five.Normalize23
open Tetra FourVertex Real Stack23
open Panel13 (wide pay left)
set_option maxHeartbeats 4100000
set_option maxRecDepth 29000

def det (u v : Plane) := u.1*v.2-u.2*v.1
def basis (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z.1 • u+z.2 • v
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' t y := by simp [smul_add,smul_smul]

lemma bijective {u v : Plane} (p : det u v≠0) :
    Function.Bijective (basis u v) := by
  have back (w : Plane) :
      basis u v (det w v/det u v,det u w/det u v)=w := by
    unfold det at p
    ext <;> simp only [basis,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,det] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff p] <;> ring
  have h : Function.Surjective (basis u v) := fun w => ⟨_,back w⟩
  exact ⟨(LinearMap.injective_iff_surjective).mpr h,h⟩

lemma wide_basis {H : Vertex → Plane} (p : wide H) :
    ∃ i j : Vertex, det (H i-H 0) (H j-H 0)≠0 := by
  obtain ⟨i,m⟩ := p (1,0) (by simp) 0
  have n : left (H i-H 0) ≠ 0 := by
    intro z
    have v := congrArg Prod.snd z
    simp only [left,Prod.fst_sub,Prod.snd_zero,neg_eq_zero] at v
    apply m
    simp [pay,sub_eq_zero.mp v]
  obtain ⟨j,k⟩ := p _ n 0
  refine ⟨i,j,?_⟩
  intro z
  apply k
  simp only [pay,left,det,Prod.fst_sub,Prod.snd_sub] at z ⊢
  linarith only [z]

lemma indices (i j : Vertex) :
    i≠0 → j≠0 → i≠j → ∃ m n : Vertex, ∀ k : Vertex,
      k=0 ∨ k=i ∨ k=j ∨ k=m ∨ k=n := by
  revert i j;decide +kernel

def map (L : Plane →ₗ[ℝ] Plane) (o : Plane) : Plane →ᵃ[ℝ] Plane :=
  L.toAffineMap + AffineMap.const ℝ Plane o

def chart (H : Vertex → Plane) (W D : Plane) (L : Plane →ₗ[ℝ] Plane) (o : Plane) :=
  Function.Bijective L ∧ map L o '' polygon 0 1 W D = convexHull ℝ (Set.range H)

theorem exists_chart {H : Vertex → Plane} (p : wide H) :
    ∃ W D L o, chart H W D L o := by
  obtain ⟨i,j,d⟩ := wide_basis p
  have n : i≠0 := by intro h;apply d;simp [h,det]
  have m : j≠0 := by intro h;apply d;simp [h,det]
  have r : i≠j := by intro h;apply d;simp [h,det,mul_comm]
  obtain ⟨k,l,u⟩ := indices i j n m r
  let L := basis (H i-H 0) (H j-H 0)
  have b : Function.Bijective L := bijective d
  obtain ⟨W,f⟩ := b.2 (H k-H 0)
  obtain ⟨V,g⟩ := b.2 (H l-H 0)
  let D := V-W
  let F := map L (H 0)
  have q : F ∘ vertices 0 1 W D=H ∘ ![0,i,j,k,l] := by
    funext x
    change L (vertices 0 1 W D x)+H 0=H _
    fin_cases x
    · change L 0+H 0=H 0;rw [map_zero,zero_add]
    · change L (1,0)+H 0=H i;simp [L,basis]
    · change L (0,1)+H 0=H j;simp [L,basis]
    · change L W+H 0=H k;rw [f,sub_add_cancel]
    change L (W+(V-W))+H 0=H l
    rw [add_sub_cancel, g,sub_add_cancel]
  refine ⟨W,D,L,H 0,b,?_⟩
  change F '' convexHull ℝ (Set.range (vertices 0 1 W D)) = _
  rw [AffineMap.image_convexHull,←Set.range_comp,q]
  have eq : Set.range (H ∘ ![0,i,j,k,l])=Set.range H := by
    refine Set.Subset.antisymm (Set.range_comp_subset_range _ _) ?_
    rintro _ ⟨x,rfl⟩
    rcases u x with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  rw [eq]
#print axioms exists_chart
end Five.Normalize23
