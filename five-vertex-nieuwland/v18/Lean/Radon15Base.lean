import Radon15
/-! Put a longest edge of the three remaining points first and
transport the affine relation without changing its signs. -/
noncomputable section
namespace Five.Radon15
open Tetra FourVertex Radon5 Passage5 Meter Polar
set_option maxHeartbeats 4300000
set_option maxRecDepth 30000
variable {P : Solid} {r : Radon5.Data}

theorem sorted (h : Mark P r) :
    ∃ (σ : Equiv.Perm Vertex) (s : Radon5.Data), Mark (P ∘ σ) s ∧
      dist (P (σ 2)) (P (σ 0)) ≤ dist (P (σ 1)) (P (σ 0)) ∧
      dist (P (σ 2)) (P (σ 1)) ≤ dist (P (σ 1)) (P (σ 0)) := by
  have base (σ : Equiv.Perm Vertex) (a : σ 3=3) (b : σ 4=4) :
      Mark (P ∘ σ) (r ∘ σ) := by
    refine ⟨reorder h.toRelation σ,by simpa [a] using h.first,by simpa [b] using h.last,?_⟩
    intro k f g
    apply h.rest
    · exact fun eq => f (σ.injective (eq.trans a.symm))
    exact fun eq => g (σ.injective (eq.trans b.symm))
  rcases le_total (dist (P 2) (P 0)) (dist (P 1) (P 0)) with k|k
  · rcases le_total (dist (P 2) (P 1)) (dist (P 1) (P 0)) with l|l
    · exact ⟨.refl _,_,h,k,l⟩
    refine ⟨_,_,base (Equiv.swap 0 2) (by decide) (by decide),?_,?_⟩
    · change dist (P 0) (P 2) ≤ dist (P 1) (P 2)
      rw [dist_comm,dist_comm (P 1)];exact k.trans l
    change dist (P 0) (P 1) ≤ dist (P 1) (P 2)
    rw [dist_comm,dist_comm (P 1) (P 2)];exact l
  rcases le_total (dist (P 2) (P 1)) (dist (P 2) (P 0)) with l|l
  · refine ⟨_,_,base (Equiv.swap 1 2) (by decide) (by decide),k,?_⟩
    change dist (P 1) (P 2) ≤ dist (P 2) (P 0)
    rw [dist_comm];exact l
  refine ⟨_,_,base (Equiv.swap 0 2) (by decide) (by decide),?_,?_⟩
  · change dist (P 0) (P 2) ≤ dist (P 1) (P 2)
    rw [dist_comm,dist_comm (P 1)];exact l
  change dist (P 0) (P 1) ≤ dist (P 1) (P 2)
  rw [dist_comm,dist_comm (P 1) (P 2)];exact k.trans l

theorem move (h : Mark P r) (f : Motion) (k : ℝ) :
    Mark (fun i => f (k • P i)) r := by
  refine ⟨⟨h.mass,?_,h.norm⟩,h.first,h.last,h.rest⟩
  have loc (x : Space) : f x = f.linearIsometryEquiv x + f 0 := by
    have a : f (x+(0:Space)) = f.linearIsometryEquiv x + f 0 := f.map_vadd (0:Space) x
    rwa [add_zero] at a
  calc
    _ = ∑ i, (f.linearIsometryEquiv (k • r i • P i)+r i • f 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [loc (k • P i),smul_add,map_smul,map_smul,map_smul,smul_comm k]
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_smul,h.mass,zero_smul,add_zero,
        ←map_sum,←Finset.smul_sum,h.disp,smul_zero,map_zero]

theorem marked_base (h : Full P) (e : Extreme P) :
    ∃ (Q : Solid) (s : Radon5.Data), Mark Q s ∧ Full Q ∧ Q 0=O ∧ Q 1=A ∧
      dist (Q 2) O ≤ 1 ∧ dist (Q 2) A ≤ 1 ∧ number (hull Q)=number (hull P) := by
  obtain ⟨σ,t,g⟩ := mark P e
  obtain ⟨τ,r,l,a,b⟩ := sorted g
  let W := P ∘ (τ.trans σ)
  have eq : hull W = hull P := reindex P _
  have f : Full W := by unfold Full;rw [eq];exact h
  have ne : W 1≠W 0 := ((Passage5.injective e).comp (τ.trans σ).injective).ne (by decide)
  let k := (dist (W 1) (W 0))⁻¹
  have pk : 0<k := inv_pos.mpr (dist_pos.mpr ne)
  have z : dist (k • W 1) (k • W 0) = dist A O := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pk,oa]
    exact inv_mul_cancel₀ (dist_pos.mpr ne).ne'
  obtain ⟨F,u,v,_⟩ := carry (k • W 0) (k • W 1) (k • W 1) O A A z z (by simp)
  refine ⟨_,r,move (P:=W) l F k,full_move f F pk,u,v,?_,?_,?_⟩
  · rw [←u,F.isometry.dist_eq,←oa,←z,dist_smul₀,dist_smul₀]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  · rw [←v,F.isometry.dist_eq,←oa,←z,dist_smul₀,dist_smul₀]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  rw [Move.rebase F pk.ne' W,eq]
#print axioms marked_base
end Five.Radon15
