import Passage14

/-! Diameter normalization retaining the pullback of directional widths.
The normalization is the one in BoxNormal. The lower bound here is
homogeneous and can be used in charts without a prescribed diameter. -/
noncomputable section
namespace Five.Strip15
open Tetra FourVertex Meter Polar Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000

def Sound (P : Solid) : Prop :=
  ∀ (i j : Vertex) (n : Space), ⟪n,n⟫=1 →
    ∃ k l, 0.0086*dist (P i) (P j) < ⟪n,P k⟫ - ⟪n,P l⟫

private lemma pull (P : Solid) (r : ℝ) (pr : 0<r) (f : Motion) (σ : Equiv.Perm Vertex)
    (h : Sound (fun i => f (r • P (σ i)))) : Sound P := by
  intro i j n sn
  let R := f.linearIsometryEquiv
  have loc (x : Space) : f x = R x + f 0 := by
    have u : f (x+(0:Space)) = R x + f 0 := f.map_vadd (0:Space) x
    simpa using u
  obtain ⟨k,l,t⟩ := h (σ.symm i) (σ.symm j) (R n) (by rw [R.inner_map_map,sn])
  simp only [σ.apply_symm_apply] at t
  rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,
      abs_of_pos pr,loc (r • P (σ k)),loc (r • P (σ l)),inner_add_right,inner_add_right,R.inner_map_map,
      R.inner_map_map,real_inner_smul_right,real_inner_smul_right] at t
  refine ⟨σ k,σ l,lt_of_mul_lt_mul_left ?_ pr.le⟩
  linarith only [t]

private lemma pull_permutation (P : Solid) (σ : Equiv.Perm Vertex) (h : Sound (P ∘ σ)) :
    Sound P := by
  apply pull P 1 zero_lt_one (AffineIsometryEquiv.refl ℝ Space) σ
  change Sound (fun i => (1:ℝ) • P (σ i))
  simp only [one_smul]
  exact h

private lemma label_pull {P : Solid} (h : Full P) :
    ∃ Q : Solid, Full Q ∧ diamFirst Q ∧ Q 1 ≠ Q 0 ∧ number (hull Q) = number (hull P) ∧
      (Sound Q → Sound P) := by
  obtain ⟨⟨i,j⟩,_,big⟩ := Finset.exists_max_image Finset.univ
    (fun p : Vertex × Vertex => dist (P p.1) (P p.2)) Finset.univ_nonempty
  have ne : P i ≠ P j := by
    intro v
    have same (a : Vertex) : P a = P 0 := by
      have u : dist (P a) (P 0) ≤ dist (P i) (P j) := big (a,0) (Finset.mem_univ _)
      rw [v,dist_self] at u
      exact dist_eq_zero.mp (le_antisymm u dist_nonneg)
    have e : Set.range P = {P 0} := by
      ext a
      constructor
      · rintro ⟨w,rfl⟩;exact same w
      · rintro rfl; exact ⟨0,rfl⟩
    unfold Full hull at h
    rw [e,convexHull_singleton,interior_singleton] at h
    exact Set.not_nonempty_empty h
  let s := Equiv.swap 1 i
  let t := Equiv.swap 0 (s.symm j)
  have split : (1:Vertex) ≠ s.symm j := by
    intro b
    apply ne
    have w := congrArg s b
    rw [s.apply_symm_apply,show s 1=i from Equiv.swap_apply_left _ _] at w
    rw [w]
  have e : (s 1)=i := Equiv.swap_apply_left _ _
  have a : (P ∘ (t.trans s)) 1=P i := by simp [t,Equiv.swap_apply_of_ne_of_ne (by decide : (1:Vertex) ≠ 0) split,e]
  have b : (P ∘ (t.trans s)) 0=P j := by simp [t]
  have d : diamFirst (P ∘ (t.trans s)) := by
    intro u v
    rw [a,b]; exact big ((t.trans s) u,(t.trans s) v) (Finset.mem_univ _)
  refine ⟨_,?_,d,by rw [a,b]; exact ne,by rw [reindex],pull_permutation P _⟩
  unfold Full;rw [reindex];exact h

private lemma diameter_pull {P : Solid} (h : Full P) :
    ∃ Q : Solid, Full Q ∧ diamFirst Q ∧ Q 0=O ∧ Q 1=A ∧ number (hull Q) = number (hull P) ∧
      (Sound Q → Sound P) := by
  obtain ⟨Q,hq,big,ne,k,back⟩ := label_pull h
  let r := (dist (Q 1) (Q 0))⁻¹
  have pr : 0 < r := inv_pos.mpr (dist_pos.mpr ne)
  have e : dist (r • Q 1) (r • Q 0) = dist A O := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pr,oa]
    exact inv_mul_cancel₀ (dist_pos.mpr ne).ne'
  obtain ⟨f,a,b,_⟩ := carry (r • Q 0) (r • Q 1) (r • Q 1) O A A e e (by simp)
  exact ⟨_,full_move hq f pr,shrink big f,a,b,(Move.rebase f pr.ne' Q).trans k,
    fun h => back (pull Q r pr f (Equiv.refl _) h)⟩

private lemma height_pull {P : Solid} (h : Full P) :
    ∃ (Q : Solid) (u : ℝ), Full Q ∧ diamFirst Q ∧ Q 0 = O ∧ Q 1 = A ∧ 0 < u ∧
      Q 2 1 = u ∧ Q 2 2 = 0 ∧ (∀ i, rad (Q i) ≤ u^2) ∧ number (hull Q) = number (hull P) ∧
      (Sound Q → Sound P) := by
  obtain ⟨W,hw,d,o,e,c,back⟩ := diameter_pull h
  obtain ⟨i,pi⟩ := not_flat hw
  obtain ⟨k,_,big⟩ := Finset.exists_max_image Finset.univ (fun i => rad (W i)) Finset.univ_nonempty
  have pos : 0 < rad (W k) := lt_of_lt_of_le (show 0 < rad (W i) by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero pi) (sq_nonneg _)) (big i (Finset.mem_univ _))
  have k0 : (0:Vertex) ≠ k := by rintro rfl; norm_num [o,O,rad] at pos
  have k1 : (1:Vertex) ≠ k := by rintro rfl; norm_num [e,A,rad] at pos
  let s := Equiv.swap 2 k
  have s0 : s 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) k0
  have s1 : s 1=1 := Equiv.swap_apply_of_ne_of_ne (by decide) k1
  have s2 : s 2=k := Equiv.swap_apply_left _ _
  let u := √(rad (W k))
  have pu : 0 < u := sqrt_pos.mpr pos
  have eu : u^2 = rad (W k) := sq_sqrt pos.le
  let p : Space := !₂[W k 0,u,0]
  have r : rad p = rad (W k) := by
    change u^2+(0:ℝ)^2 = _
    rw [eu];ring
  have a : dist (W k) O = dist p O := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d0,d0,r];rfl
  have b : dist (W k) A = dist p A := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d1,d1,r];rfl
  obtain ⟨f,g0,g1,eq⟩ := carry O A (W k) O A p rfl a b
  let Q := fun i => f ((1:ℝ) • W (s i))
  have w (i) : Q i = f (W (s i)) := by simp [Q]
  have hh : Full (W ∘ s) := by unfold Full;rw [reindex];exact hw
  have sm : diamFirst (W ∘ s) := by
    intro i j
    simp only [Function.comp_apply,s0,s1]
    exact d _ _
  have j : Q 2=p := by rw [w,s2,eq]
  refine ⟨Q,u,full_move (r:=1) hh f (by norm_num),shrink (r:=1) sm f,?_,?_,pu,?_,?_,?_,?_,fun h => back (pull W 1 zero_lt_one f s h)⟩
  · rw [w,s0,o,g0]
  · rw [w,s1,e,g1]
  · rw [j];rfl
  · rw [j];rfl
  · intro i
    rw [w,keep f g0 g1,eu];exact big _ (Finset.mem_univ _)
  · rw [show Q=(fun i => f ((1:ℝ) • (W ∘ s) i)) from rfl,Move.rebase f one_ne_zero,reindex,c]

private lemma standard_pull {P : Solid} (h : Full P) :
    ∃ X Y Z, Standard X Y Z ∧ 0 < Y 2 ∧ Full (Flat.geom X Y Z) ∧
      number (hull (Flat.geom X Y Z)) = number (hull P) ∧
      (Sound (Flat.geom X Y Z) → Sound P) := by
  obtain ⟨Q,u,f,d,o,e,p,y,z,b,eq,back⟩ := height_pull h
  let X := fun i => Q i 0
  let Y := fun i => Q i 1
  let Z := fun i => Q i 2
  have q : Flat.geom X Y Z = Q := by
    funext i; ext j; fin_cases j <;> rfl
  have g (i j) : dist (Q i) (Q j) ^2 ≤ 1 := by
    have r := d i j
    rw [e,o,oa] at r
    nlinarith [dist_nonneg (x:=Q i) (y:=Q j)]
  refine ⟨X,Y,Z,?_,by unfold Y;rw [y];exact p,by rw [q];exact f,by rw [q];exact eq,by rw [q];exact back⟩
  refine ⟨by simp [X,o,O],by simp [X,e,A],by simp [Y,o,O],by simp [Y,e,A],
    by simp [Z,o,O],by simp [Z,e,A],z,?_,?_,?_⟩
  · intro i
    have a := g i 0
    have l := g i 1
    rw [o,d0] at a; rw [e,d1] at l
    have nn : 0 ≤ rad (Q i) := by unfold rad;positivity
    unfold X;constructor <;> nlinarith
  · intro i
    unfold Y;rw [y];exact b i
  · intro i j
    have a := g i j
    simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq,sq_abs] at a
    exact a

theorem lower_width {P : Solid} (h : Full P) (bad : number (hull P) < 1.0073) :
    Sound P := by
  obtain ⟨X,Y,Z,m,p,f,e,b⟩ := standard_pull h
  apply b
  intro i j n un
  obtain ⟨k,l,w⟩ := Broad13.forced m p f (e.trans_lt bad) n un
  have d : dist (Flat.geom X Y Z i) (Flat.geom X Y Z j) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
    simp only [Real.dist_eq,sq_abs,Flat.geom]
    exact m.2.2.2.2.2.2.2.2.2 i j
  exact ⟨k,l,by linarith only [d,w]⟩

#print axioms lower_width
end Five.Strip15
