import OrientStrong
noncomputable section
namespace Five.Radial
open Tetra Metric FourVertex Radon5
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {P : Solid} {c : Space} {r : Data} {i j : Vertex}

theorem crossing (m : ∀ i, ‖P i‖ ≤ 1) (dP : ∀ k l, dist (P k) (P l) ≤ 1)
    (b : WellInside P) (h : Relation P r) (minr : ∀ k, rho ≤ |r k|) (ne : i ≠ j)
    (a : 0 < r i) (d : 0 < r j) (sg : ∀ k, k ≠ i → k ≠ j → r k ≤ 0)
    (flat : ∀ k, k ≠ i → k ≠ j → P k 2 = 0) :
    target < number (hull P) := by
  obtain ⟨sum,eq⟩ := center_formula h ne a d sg
  have z := Thick.zsum ne h flat
  obtain ⟨v,inside⟩ := ball b
  have leap := Thick.wide ((Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/10^6 ≤ 1/7000)).trans inside) a d flat z
  obtain ⟨u,_,_,_,_⟩ := Thick.ray_spec (m i) (m j) leap
  have nz : P i 2-P j 2 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/2000000).trans_le leap)
  let t := 5*rho/7000
  have pos : 0 < t := by norm_num [t,rho]
  have fix : closedBall (center P r) t ⊆ hull P :=
    b (fun k => |r k|) h.norm (5*rho) (by norm_num [rho]) (fun k => by linarith only [minr k])
  suffices s : Swivel.Setup P (Thick.waist i j) (Thick.ray (P i-P j)) t from
    lt_trans (by norm_num [target,t,rho] : target < 1+t^2/3240000)
      (Swivel.gain _ _ _ _ (full pos fix) s pos (by norm_num [t,rho]))
  refine ⟨Thick.inhabited i j,u,?_,?_⟩
  · intro k hk
    obtain ⟨s,w⟩ := (Finset.mem_filter.mp hk).2
    exact flat k s w
  · intro k hk
    have e : P k - P k 2 • Thick.ray (P i-P j) = center P r := by
      rw [Thick.ray,PiLp.sub_apply,smul_smul,eq]
      by_cases x : k=i
      · have rel : P i 2 * (P i 2 - P j 2)⁻¹ = 2*r j := by
          rw [←div_eq_mul_inv,div_eq_iff nz]
          linear_combination 2*z - P i 2 * sum
        rw [x,rel,smul_sub,show 2*r i=1-2*r j by linarith,sub_smul,one_smul];abel
      · have y : k=j := by
          by_contra y;exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k,x,y⟩)
        have rel : P j 2 * (P i 2 - P j 2)⁻¹ = -(2*r i) := by
          rw [←div_eq_mul_inv,div_eq_iff nz]
          linear_combination 2*z - P j 2 * sum
        rw [y,rel,neg_smul,smul_sub,show 2*r j=1-2*r i by linarith,sub_smul,one_smul];abel
    rw [←e] at fix
    exact ⟨_,short dP pos u _ fix,fix⟩
lemma above (h : closedBall c (9/70000) ⊆ hull P) :
    ∃ i, c 2 + 9/70000 ≤ P i 2 := by
  let L := EuclideanSpace.proj (𝕜:=ℝ) (2 : Fin 3)
  let v : Space := !₂[0,0,9/70000]
  obtain ⟨i,_,u⟩ := Finset.exists_max_image Finset.univ (fun i => P i 2) Finset.univ_nonempty
  have k : hull P ⊆ {x : Space | L x ≤ P i 2} :=
    convexHull_min (Set.range_subset_iff.mpr (fun j => u _ (Finset.mem_univ j)))
      (convex_halfSpace_le L.toLinearMap.isLinear _)
  have w : c+v ∈ hull P := by
    apply h
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    rw [Real.sqrt_le_iff];norm_num [v]
  exact ⟨i,k w⟩

lemma below (h : closedBall c (9/70000) ⊆ hull P) :
    ∃ i, P i 2 ≤ c 2 - 9/70000 := by
  let L := EuclideanSpace.proj (𝕜:=ℝ) (2 : Fin 3)
  let v : Space := !₂[0,0,9/70000]
  obtain ⟨i,_,u⟩ := Finset.exists_min_image Finset.univ (fun i => P i 2) Finset.univ_nonempty
  have k : hull P ⊆ {x : Space | P i 2 ≤ L x} :=
    convexHull_min (Set.range_subset_iff.mpr (fun j => u _ (Finset.mem_univ j)))
      (convex_halfSpace_ge L.toLinearMap.isLinear _)
  have w : c-v ∈ hull P := by
    apply h
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    rw [Real.sqrt_le_iff];norm_num [v]
  exact ⟨i,k w⟩

lemma one_far (h : closedBall c (9/70000) ⊆ hull P) {j : Vertex}
    (other : ∀ i, i ≠ j → |P i 2| ≤ 1/10^39) : 1/2000000 ≤ |P j 2 - c 2| := by
  obtain ⟨p,up⟩ := above h
  obtain ⟨q,lo⟩ := below h
  by_cases k : p=j
  · subst p;exact le_abs.mpr (Or.inl (by linarith))
  by_cases u : q=j
  · subst q;exact le_abs.mpr (Or.inr (by linarith))
  have m : (1:ℝ)/10^39 < 9/70000 := by norm_num
  linarith only [up,lo,m,(abs_le.mp (other p k)).2,(abs_le.mp (other q u)).1]

lemma flattened (dP : ∀ k l, dist (P k) (P l) ≤ 1)
    (b : closedBall c (9/70000) ⊆ hull P) (flat : ∀ k, k ≠ j → P k 2 = 0) :
    target*(1+6*rho) < number (hull P) := by
  have p : (0:ℝ)<9/70000 := by norm_num
  have far := one_far b (j:=j) (by intro k hk; rw [flat k hk,abs_zero];norm_num)
  have nz : (P j-c) 2 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/2000000).trans_le far)
  let g := Thick.ray (P j-c)
  have u : g 2 = 1 := inv_mul_cancel₀ nz
  have a : Swivel.Setup P (Finset.univ.erase j) g (9/70000) := by
    refine ⟨?_,u,fun i h => flat i (Finset.mem_erase.mp h).1,?_⟩
    · obtain ⟨k,h⟩ := (show ∀ j : Vertex, ∃ k : Vertex, k≠j by decide +kernel) j
      exact ⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
    · intro i no
      have e : i=j := by simpa using no
      subst i
      have F : P j - ((P j-c) 2) • g = c := by
        rw [show g=((P j-c) 2)⁻¹ • (P j-c) from rfl,smul_inv_smul₀ nz,sub_sub_cancel]
      have h : closedBall (P j-((P j-c) 2) • g) (9/70000) ⊆ hull P := by rw [F];exact b
      exact ⟨_,short dP p u _ h,h⟩
  exact lt_trans (by norm_num [target,rho] : target*(1+6*rho) < 1+(9/70000)^2/3240000)
    (Swivel.gain _ _ _ _ (full p b) a p (by norm_num))

#print axioms crossing
#print axioms flattened
end Five.Radial
