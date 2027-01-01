import Passage25
/-! A closed triangular prism decomposed into three tetrahedra.
The midpoint split permits an arbitrary ordered edge. -/
noncomputable section
namespace Five.Prism26
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

abbrev V := Fin 3 → ℝ
abbrev Tet := Fin 4 → V
def h : ℝ := 433/500
def A : V := ![0,0,0]
def B : V := ![1,0,0]
def C : V := ![1/2,h,0]
def d : V := ![0,0,h]

def roots : Fin 3 → Tet :=
  ![![A,B,C,C+d],![A,B,B+d,C+d],![A,A+d,B+d,C+d]]

def child (P : Tet) (i j : Fin 4) : Tet :=
  Function.update P i ((1/2:ℝ) • (P i+P j))

variable {P : Tet} {z : V}

theorem weights (m : z ∈ convexHull ℝ (Set.range P)) :
    ∃ w : Fin 4 → ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ ∀ j, (∑ i,w i*P i j)=z j := by
  rw [convexHull_range_eq_exists_affineCombination] at m
  obtain ⟨s,x,p,b,v⟩ := m
  rw [Finset.affineCombination_eq_linear_combination _ _ _ b] at v
  refine ⟨fun i => if i∈s then x i else 0,?_,?_,?_⟩
  · intro i;dsimp;split
    · exact p i (by assumption)
    exact le_rfl
  · simpa [←Finset.sum_filter] using b
  intro j
  rw [←v]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_mul,zero_mul,
    ←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

lemma combine (w : Fin 4 → ℝ) (p : ∀ i,0≤w i) (s : (∑ i,w i)=1)
    (v : ∀ j,(∑ i,w i*P i j)=z j) : z ∈ convexHull ℝ (Set.range P) := by
  have e : (∑ i,w i • P i)=z := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using v j
  rw [←e]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => p i) s
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

lemma half {i j : Fin 4} {w : Fin 4 → ℝ}
    (p : ∀ i,0≤w i) (s : (∑ i,w i)=1) (v : ∀ j,(∑ i,w i*P i j)=z j)
    (le : w i ≤ w j) :
    z ∈ convexHull ℝ (Set.range (child P i j)) := by
  let a := fun k => w k + (if k=i then w i else 0) - (if k=j then w i else 0)
  refine combine a ?_ ?_ ?_
  · intro k
    by_cases e : k=j
    · subst k
      simp only [a,ite_true]
      split <;> linarith only [le,p i]
    simp only [a,e,ite_false,sub_zero]
    exact add_nonneg (p k) (by split <;> first | exact p _ | exact le_rfl)
  · simp [a,Finset.sum_sub_distrib,Finset.sum_add_distrib,s]
  intro l
  have eq (k : Fin 4) : a k*child P i j k l =
      w k*P k l + (if k=i then w i*P j l else 0) - (if k=j then w i*P j l else 0) := by
    by_cases e : k=i
    · subst k
      by_cases f : i=j
      · subst j
        have upd : child P i i i=P i := by
          simp only [child,Function.update_self]
          module
        rw [upd]
        simp [a]
      simp [a,child,f];ring
    by_cases f : k=j
    · subst k
      simp [a,child,e];ring
    simp [a,child,e,f]
  simp_rw [eq]
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,v]

theorem split (i j : Fin 4) (mem : z ∈ convexHull ℝ (Set.range P)) :
    z ∈ convexHull ℝ (Set.range (child P i j)) ∨
    z ∈ convexHull ℝ (Set.range (child P j i)) := by
  obtain ⟨w,p,s,v⟩ := weights mem
  exact (le_total (w i) (w j)).imp (half p s v) (half p s v)

theorem cover {x y r : ℝ} (yl : 0≤y) (yh : y≤h)
    (le : y/2≤h*x) (ri : h*x+y/2≤h) (rl : 0≤r) (rh : r≤1) :
    ∃ k, ![x,y,h*r] ∈ convexHull ℝ (Set.range (roots k)) := by
  let a := 1-x-y/(2*h)
  let b := x-y/(2*h)
  let c := y/h
  have p : 0≤a := by unfold a h;unfold h at ri;field_simp;linarith only [ri]
  have q : 0≤b := by unfold b h;unfold h at le;field_simp;linarith only [le]
  have ratio : 0≤c ∧ c≤1 := by
    unfold c
    exact ⟨div_nonneg yl (by norm_num [h]),(div_le_iff₀ (by norm_num [h] : 0<h)).mpr (by simpa using yh)⟩
  have g := ratio.1
  have e : a+b+c=1 := by unfold a b c h;ring
  rcases le_total r c with k|k
  · refine ⟨0,combine ![a,b,c-r,r] ?_ ?_ ?_⟩
    · intro i;fin_cases i <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_succ];linarith
    intro i;fin_cases i <;> norm_num [Fin.sum_univ_succ,roots,A,B,C,d,a,b,c,h] <;> ring
  rcases le_total r (c+b) with j|j
  · refine ⟨1,combine ![a,c+b-r,r-c,c] ?_ ?_ ?_⟩
    · intro i;fin_cases i <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_succ];linarith
    intro i;fin_cases i <;> norm_num [Fin.sum_univ_succ,roots,A,B,C,d,a,b,c,h] <;> ring
  refine ⟨2,combine ![1-r,r-c-b,b,c] ?_ ?_ ?_⟩
  · intro i;fin_cases i <;> norm_num <;> linarith
  · norm_num [Fin.sum_univ_succ];ring
  intro i;fin_cases i <;> norm_num [Fin.sum_univ_succ,roots,A,B,C,d,a,b,c,h] <;> ring

#print axioms weights
#print axioms split
#print axioms cover
end Five.Prism26
