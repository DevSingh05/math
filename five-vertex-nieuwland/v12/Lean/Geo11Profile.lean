import Geo11Count
/-! Anchor the probes at an actual longest residual. The anchor
cannot be the unblocked direction. -/
noncomputable section
namespace Five.Geo11
open Rod Rod.Triple Rod.Seven Real
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

lemma directed {X : Data} (mono : StrictMono X) {Y Z : Data} {D : ℝ} (dp : 0 < D)
    (best : ∀ n, coeff X Y n ^ 2+coeff X Z n ^ 2 ≤ D^2)
    {m : Fin 10} (top : coeff X Y m ^ 2+coeff X Z m ^ 2 = D^2) :
    ∃ p q : ℝ, p^2+q^2=1 ∧ Strip X (Dot p q (Y,Z)) (0.975*D) := by
  let u := coeff X Y m / D
  let v := coeff X Z m / D
  have g : u^2+v^2=1 := by
    unfold u v;rw [div_pow,div_pow,←add_div,top,div_self (by positivity)]
  obtain ⟨i,h⟩ := narrow mono g (p:=(Y,Z)) dp best
  have neq : i≠0 := by
    rintro rfl
    have f := h m
    rw [linear] at f
    have j : U u v 0 * coeff X Y m + V u v 0 * coeff X Z m = D := by
      norm_num [U,V,a,b,param,Px,Py,Pz,u,v]
      field_simp
      linarith only [top]
    change |U u v 0 * coeff X Y m + V u v 0 * coeff X Z m| ≤ _ at f
    rw [j,abs_of_pos dp] at f
    norm_num [price] at f
    linarith
  have k : price i=0.975 := by unfold price;rw [ite_eq_right_iff];exact fun z => (neq z).elim
  rw [k] at h
  exact ⟨_,_,rot g i,cover (by positivity) h⟩

theorem profile {X Y Z : Data} (inj : Function.Injective X) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (h : 0<Y 2) (l : ∀ i, 0≤X i) (w : ∀ i, X i≤1) :
    ∃ (p q D : ℝ) (i j k : Vertex) (t : ℝ), p^2+q^2=1 ∧ 0 < D ∧ At X i j k t ∧
      (res Y i j k t)^2 + (res Z i j k t)^2 = D^2 ∧
      Strip X (Dot p q (Y,Z)) (0.975*D) := by
  let σ := Tuple.sort X
  have mono : StrictMono (X ∘ σ) := fun i j z =>
    lt_of_le_of_ne (Tuple.monotone_sort X z.le) ((inj.comp σ.injective).ne z.ne)
  let f (m : Fin 10) := coeff (X ∘ σ) (Y ∘ σ) m ^ 2 + coeff (X ∘ σ) (Z ∘ σ) m ^ 2
  obtain ⟨m,_,best⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let D := √(f m)
  have nonneg : 0 ≤ f m := by unfold f;positivity
  have de : D^2=f m := Real.sq_sqrt nonneg
  have bound (i) : f i ≤ D^2 := (best i (Finset.mem_univ _)).trans_eq de.symm
  have pos : 0 < f m := by
    have e : At X 0 2 1 (X 2) := ⟨l 2,w 2,by simp [x0,x1],by rw [x0,x1]; norm_num⟩
    have g : |coeff X Y 0| = Y 2 := by
      change |value X Y 0 1 2| = _
      rw [swap2,evaluate e]
      simp [res,y0,y1,abs_of_pos h]
    have b := unshuffle (X:=X ∘ σ) (Y:=Y ∘ σ) (Z:=Z ∘ σ) σ.symm bound 0
    simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,de] at b
    have p : 0 < coeff X Y 0 ^ 2 := by rw [←sq_abs,g];exact sq_pos_of_pos h
    exact (add_pos_of_pos_of_nonneg p (sq_nonneg _)).trans_le b
  have dp : 0 < D := Real.sqrt_pos_of_pos pos
  obtain ⟨i,j,k,t,ht,hr⟩ := realize (X:=X ∘ σ) (Y:=Y ∘ σ) (Z:=Z ∘ σ) m pos
  obtain ⟨p,q,u,r⟩ := directed (Y:=Y ∘ σ) (Z:=Z ∘ σ) mono dp bound (m:=m) de.symm
  refine ⟨p,q,D,σ i,σ j,σ k,t,u,dp,⟨ht.lo,ht.hi,ht.eq,ht.span⟩,hr.trans de.symm,?_⟩
  intro i j k t h
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  obtain ⟨c,rfl⟩ := σ.surjective k
  exact r a b c t ⟨h.lo,h.hi,h.eq,h.span⟩

#print axioms profile
end Five.Geo11
