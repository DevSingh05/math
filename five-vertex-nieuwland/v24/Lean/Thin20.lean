import Sparse20
import Turn20
/-! Sparsify a lift while preserving a specified linear inequality.
The support reduction follows the ratio argument in Mathlib's
Caratheodory.mem_convexHull_erase. Here the dependence is taken only
after projection, with its sign determined by the chosen functional. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Finset
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000

lemma priced_direction (P : Solid) (L : Space →ₗ[ℝ] Plane) (F : Space →ₗ[ℝ] ℝ)
    (S : Finset Vertex) (large : 3<S.card) :
    ∃ g : Vertex → ℝ, ∑ i∈S, g i=0 ∧ L (∑ i∈S, g i • P i)=0 ∧
      F (∑ i∈S, g i • P i)≤0 ∧ ∃ i∈S, 0<g i := by
  let v : Vertex → ℝ × Plane := fun i => (1,L (P i))
  have dep : ¬LinearIndepOn ℝ v (↑S : Set Vertex) := by
    intro h
    have t := (show LinearIndependent ℝ (fun i : S => v i) from h).fintype_card_le_finrank
    have dim : Module.finrank ℝ Plane=2 := by rw [Module.finrank_prod];simp
    rw [Fintype.card_coe,Module.finrank_prod,dim,Module.finrank_self] at t
    exact large.not_ge t
  obtain ⟨g,d,nz⟩ := not_linearIndepOn_finset_iff.mp dep
  have z : ∑ i∈S, g i=0 := by
    simpa only [Prod.fst_sum,v,Prod.smul_fst,smul_eq_mul,mul_one,Prod.fst_zero]
      using congrArg Prod.fst d
  have l : L (∑ i∈S, g i • P i)=0 := by
    simpa only [map_sum,map_smul,Prod.snd_sum,v,Prod.smul_snd,Prod.snd_zero]
      using congrArg Prod.snd d
  rcases le_total (F (∑ i∈S, g i • P i)) 0 with neg|pos
  · exact ⟨g,z,l,neg,exists_pos_of_sum_zero_of_exists_nonzero g z nz⟩
  let u : Vertex → ℝ := fun i => -(g i)
  have sum : ∑ i∈S, u i=0 := by simp only [u,sum_neg_distrib,z,neg_zero]
  have eq : ∑ i∈S, u i • P i= -∑ i∈S, g i • P i := by simp only [u,neg_smul,sum_neg_distrib]
  refine ⟨u,sum,by rw [eq,map_neg,l,neg_zero],by rw [eq,map_neg];exact neg_nonpos.mpr pos,?_⟩
  obtain ⟨i,t,m⟩ := nz
  exact exists_pos_of_sum_zero_of_exists_nonzero u sum ⟨i,t,neg_ne_zero.mpr m⟩

lemma trim_support (P : Solid) (L : Space →ₗ[ℝ] Plane) (F : Space →ₗ[ℝ] ℝ)
    (S : Finset Vertex) (f : Vertex → ℝ) (pos : ∀ i∈S,0≤f i) (mass : ∑ i∈S, f i=1)
    (large : 3<S.card) :
    ∃ (T : Finset Vertex) (k : Vertex → ℝ), T ⊂ S ∧ (∀ i∈T,0≤k i) ∧
      ∑ i∈T,k i=1 ∧ L (∑ i∈T,k i • P i)=L (∑ i∈S,f i • P i) ∧
      F (∑ i∈S,f i • P i)≤F (∑ i∈T,k i • P i) := by
  obtain ⟨g,z,l,w,i,m,p⟩ := priced_direction P L F S large
  let A := S.filter (fun j => 0<g j)
  obtain ⟨j,r,t⟩ := exists_min_image A (fun j => f j/g j)
    (show A.Nonempty from ⟨i,mem_filter.mpr ⟨m,p⟩⟩)
  obtain ⟨hj,hg⟩ := mem_filter.mp r
  let a := f j/g j
  have ha : 0≤a := div_nonneg (pos j hj) hg.le
  let k : Vertex → ℝ := fun b => f b-a*g b
  have vanish : k j=0 := by simp [k,a,hg.ne']
  have eq : ∑ b∈S.erase j,k b • P b=(∑ b∈S,f b • P b)-a • (∑ b∈S,g b • P b) := by
    rw [sum_erase _ (by rw [vanish,zero_smul])]
    simp only [k,sub_smul,mul_smul,sum_sub_distrib,smul_sum]
  refine ⟨S.erase j,k,erase_ssubset hj,?_,?_,?_,?_⟩
  · intro b hb
    have bs := (mem_erase.mp hb).2
    change 0≤f b-a*g b
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (g b) with pb|nb
    · exact (le_div_iff₀ pb).mp (t b (mem_filter.mpr ⟨bs,pb⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ha nb).trans (pos b bs)
  · rw [sum_erase _ vanish]
    simp only [k,sum_sub_distrib,←mul_sum,z,mass,mul_zero,sub_zero]
  · rw [eq,map_sub,map_smul,l,smul_zero,sub_zero]
  rw [eq,map_sub,map_smul,smul_eq_mul]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha w]

theorem thin {P : Solid} {Y : Space} (h : Y∈hull P) (L : Space →ₗ[ℝ] Plane)
    (F : Space →ₗ[ℝ] ℝ) : ∃ Z, small P Z ∧ L Z = L Y ∧ F Y ≤ F Z := by
  rw [hull,convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨S,f,p,m,e⟩ := h
  rw [affineCombination_eq_linear_combination _ _ _ m] at e
  subst Y
  induction S using Finset.strongInduction generalizing f with
  | H S ih =>
    rcases le_or_gt S.card 3 with few|many
    · refine ⟨_,⟨S,few,?_⟩,rfl,le_rfl⟩
      exact (convex_convexHull ℝ _).sum_mem p m
        (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
    obtain ⟨T,g,r,pos,total,l,price⟩ := trim_support P L F S f p m many
    obtain ⟨Z,t,x,w⟩ := ih T r g pos total
    exact ⟨Z,t,x.trans l,price.trans w⟩
#print axioms thin
end Five.Lift20
