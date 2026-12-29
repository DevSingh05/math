import FiniteFive

/-! A centered diameter, a farthest transverse point, and two residual
symmetries. Each transformation retains a pullback of the equality shape. -/
noncomputable section
namespace Five.Zone
open Tetra FourVertex Meter Polar Real Passage5 Submodule
open scoped RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

def Reduced (x : Cells.E) : Prop :=
  x ∈ Box7.core ∧ (0 ≤ x 0 ∧ x 0 ≤ 1/2) ∧ (1/260 ≤ x 1 ∧ x 1 ≤ 0.867) ∧
  (0 ≤ x 2 ∧ x 2 ≤ 1) ∧ (0 ≤ x 5 ∧ x 5 ≤ 1) ∧ 1/530 ≤ x 4 ∧ |x 7| ≤ x 4 ∧
  x 3^2+x 4^2 ≤ x 1^2 ∧ x 6^2+x 7^2 ≤ x 1^2

structure Stage (P Q : Solid) : Prop where
  full : Full Q
  diam : ∀ i j, dist (Q i) (Q j) ≤ 1
  eq : number (hull Q) = number (hull P)
  back : SameShape Q → SameShape P

structure Axis (Q : Solid) : Prop where
  left : Q 0=O
  right : Q 1=A
  pos : 0 < Q 2 1
  zero : Q 2 2=0
  largest : ∀ i, rad (Q i) ≤ Q 2 1 ^ 2

variable {P Q : Solid}

theorem Stage.move (s : Stage P Q) (f : Motion) (σ : Equiv.Perm Vertex) :
    Stage P (fun i => f (Q (σ i))) := by
  have h : Full (Q ∘ σ) := by unfold Full;rw [reindex];exact s.full
  have k := full_move h f (r:=1) one_pos
  have e := Move.rebase f (by norm_num : (1:ℝ) ≠ 0) (Q ∘ σ)
  have b := Box7.pull Q 1 one_pos f σ
  simp only [one_smul,Function.comp_apply] at k e b
  rw [reindex] at e
  refine ⟨k,?_,e.trans s.eq,fun z => s.back (b z)⟩
  intro i j
  rw [f.isometry.dist_eq]
  exact s.diam _ _

theorem axis {P : Solid} (h : Full P) (lo : number (hull P)<1.0073) :
    ∃ Q : Solid, Stage P Q ∧ Axis Q := by
  obtain ⟨x,hx,k,back⟩ := Box7.normalize h lo
  let W := Cells.geom x
  have o : W 0 = O := rfl
  have e : W 1 = A := rfl
  have hw : Stage P W := ⟨Box7.genuine hx,hx.2.2.2,k,back⟩
  obtain ⟨i,pi⟩ := not_flat hw.full
  obtain ⟨j,_,big⟩ := Finset.exists_max_image Finset.univ (fun i => rad (W i)) Finset.univ_nonempty
  have pos : 0 < rad (W j) := lt_of_lt_of_le (show 0 < rad (W i) by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero pi) (sq_nonneg _)) (big i (Finset.mem_univ _))
  have j0 : (0:Vertex) ≠ j := by rintro rfl; norm_num [o,O,rad] at pos
  have j1 : (1:Vertex) ≠ j := by rintro rfl; norm_num [e,A,rad] at pos
  let t := Equiv.swap 2 j
  have t0 : t 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) j0
  have t1 : t 1=1 := Equiv.swap_apply_of_ne_of_ne (by decide) j1
  have t2 : t 2=j := Equiv.swap_apply_left _ _
  let u := √(rad (W j))
  have pu : 0 < u := sqrt_pos.mpr pos
  have eu : u^2 = rad (W j) := sq_sqrt pos.le
  let p : Space := !₂[W j 0,u,0]
  have r : rad p = rad (W j) := by
    change u^2+(0:ℝ)^2 = _
    rw [eu];ring
  have a : dist (W j) O = dist p O := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d0,d0,r];rfl
  have b : dist (W j) A = dist p A := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d1,d1,r];rfl
  obtain ⟨f,g0,g1,eq⟩ := carry O A (W j) O A p rfl a b
  refine ⟨_,hw.move f t,?_,?_,?_,?_,?_⟩
  · rw [t0,o,g0]
  · rw [t1,e,g1]
  · rw [t2,eq];exact pu
  · rw [t2,eq];rfl
  · intro n
    rw [t2,eq,keep f g0 g1]
    exact (big (t n) (Finset.mem_univ _)).trans_eq eu.symm

def flipX : Motion :=
  (ℝ ∙ A)ᗮ.reflection.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Space A)
def flipZ : Motion := (ℝ ∙ (!₂[0,0,1]:Space))ᗮ.reflection.toAffineIsometryEquiv

lemma flipX_at (p : Space) : flipX p = !₂[1-p 0,p 1,p 2] := by
  change A + (ℝ ∙ A)ᗮ.reflection p = _
  have u : ‖A‖^2 = 1 := by rw [←real_inner_self_eq_norm_sq];simp only [A,Five.triple];norm_num
  have e : ⟪A,p⟫ = p 0 := by
    simp [A,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  rw [reflection_orthogonal_apply,reflection_singleton_apply,e]
  simp only [RCLike.ofReal_real_eq_id,id_eq,u,div_one,two_smul]
  ext i;fin_cases i <;> simp [A];ring

lemma flipZ_at (p : Space) : flipZ p = !₂[p 0,p 1,-p 2] := by
  let J : Space := !₂[0,0,1]
  change (ℝ ∙ J)ᗮ.reflection p = _
  have u : ‖J‖^2 = 1 := by rw [←real_inner_self_eq_norm_sq];simp only [J,Five.triple];norm_num
  have e : ⟪J,p⟫ = p 2 := by
    simp [J,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  rw [reflection_orthogonal_apply,reflection_singleton_apply,e]
  simp only [RCLike.ofReal_real_eq_id,id_eq,u,div_one,two_smul]
  ext i;fin_cases i <;> simp [J]
end Five.Zone
