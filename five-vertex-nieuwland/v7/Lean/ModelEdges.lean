import UniformBound

/-! Exact edge data for the diameter-one candidate. Two distinct poles
are determined as an unordered pair by the six distances to the equator. -/
noncomputable section
namespace Five.ModelEdges
open Tetra Real Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

def edge (P : Solid) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℝ) : Prop :=
  12*theta^2 * dist (P (σ i)) (P (σ j))^2 = y

def Exact (P : Solid) : Prop :=
  ∃ σ : Equiv.Perm Vertex,
    edge P σ 1 0 18 ∧ edge P σ 2 0 18 ∧ edge P σ 2 1 18 ∧
    (∀ i : Fin 3, edge P σ 3 i.castSucc.castSucc (6+3*theta^2)) ∧
    (∀ i : Fin 3, edge P σ 4 i.castSucc.castSucc (6+3*theta^2)) ∧
    edge P σ 3 4 (12*theta^2)

private def ref : Solid := ![!₂[2,-1,-1],!₂[-1,2,-1],!₂[-1,-1,2],
   !₂[-theta,-theta,-theta],!₂[theta,theta,theta]]

private lemma ref_eq : Eight.shape theta 0 = ref := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [Eight.shape,ref,Axis.xyz,Axis.V3.add,Axis.point,Eight.variation]

private def length (i j : Vertex) : ℝ :=
   if i = j then 0 else if i < 3 ∧ j < 3 then 18
   else if 3 ≤ i ∧ 3 ≤ j then 12*theta^2 else 6+3*theta^2

private lemma measured (i j : Vertex) : dist (ref i) (ref j)^2 = length i j := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  fin_cases i <;> fin_cases j <;> norm_num [length,ref] <;> ring

private lemma distinct : Function.Injective ref := by
  intro i j eq
  by_contra ne
  have e := measured i j
  rw [eq,dist_self,length,ite_eq_right ne] at e
  split_ifs at e <;> linarith only [e,Trap.theta_sq.1]

private lemma diameter (i j : Vertex) : dist (ref i) (ref j)^2 ≤ 12*theta^2 := by
  rw [measured,length]
  split_ifs <;> linarith only [Trap.theta_sq.1]

private lemma perm_of_range {T : Solid} (e : Set.range ref = Set.range T) :
    ∃ σ : Equiv.Perm Vertex, ∀ i, T (σ i) = ref i := by
  have each (i : Vertex) : ∃ j, T j = ref i := by
    change ref i ∈ Set.range T
    rw [←e]
    exact Set.mem_range_self i
  choose g hg using each
  have inj : Function.Injective g := by
    intro i j eq
    apply distinct
    rw [←hg i,←hg j,eq]
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,hg⟩

theorem of_same {P : Solid} (d : ∀ i j, dist (P i) (P j) ≤ 1)
    (att : ∃ i j, dist (P i) (P j) = 1) (h : SameShape P) : Exact P := by
  obtain ⟨r,f,p,e⟩ := h
  rw [ref_eq] at e
  obtain ⟨σ,k⟩ := perm_of_range e
  have eq (i j : Vertex) : r^2 * dist (P (σ i)) (P (σ j))^2 = dist (ref i) (ref j)^2 := by
    rw [←k i,←k j,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos p,mul_pow]
  have rsq : r^2 = 12*theta^2 := by
    apply le_antisymm
    · obtain ⟨i,j,g⟩ := att
      obtain ⟨i,rfl⟩ := σ.surjective i
      obtain ⟨j,rfl⟩ := σ.surjective j
      simpa only [g,one_pow,mul_one] using (eq i j).trans_le (diameter i j)
    · have u := mul_le_mul_of_nonneg_left
        (pow_le_one₀ dist_nonneg (d (σ 3) (σ 4)) (n:=2)) (sq_nonneg r)
      rw [mul_one,eq,measured] at u
      simpa [length] using u
  have each (i j) : edge P σ i j (length i j) := by
    rw [edge,←rsq,eq,measured]
  refine ⟨σ,each 1 0,each 2 0,each 2 1,?_,?_,each 3 4⟩
  · intro i; fin_cases i <;> exact each 3 _
  · intro i; fin_cases i <;> exact each 4 _

private lemma pole (v : Space) (h : ∀ i : Fin 3,
    dist v (ref i.castSucc.castSucc)^2 = 6+3*theta^2) :
    v = ref 3 ∨ v = ref 4 := by
  have a := h 0
  have b := h 1
  have c := h 2
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at a b c
  norm_num [ref,Real.dist_eq,sq_abs] at a b c
  have y : v 1 = v 0 := by linarith only [a,b]
  have z : v 2 = v 0 := by linarith only [a,c]
  rw [y,z] at a
  have e : v 0 ^ 2 = theta^2 := by linarith only [a]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with p|p
  · right; ext j; fin_cases j <;> norm_num [ref,y,z,p]
  · left; ext j; fin_cases j <;> norm_num [ref,y,z,p]

private lemma unordered {Q : Solid} (a : Q 0 = ref 0) (b : Q 1 = ref 1)
    (c : Q 2 = ref 2) (l : Q 3 = ref 3 ∨ Q 3 = ref 4)
    (r : Q 4 = ref 3 ∨ Q 4 = ref 4) (d : Q 3 ≠ Q 4) :
    Set.range ref = Set.range Q := by
  rcases l with l|l <;> rcases r with r|r
  · exact False.elim (d (l.trans r.symm))
  · have e : Q = ref := by funext i;fin_cases i <;> assumption
    rw [e]
  · let σ : Equiv.Perm Vertex := Equiv.swap 3 4
    have e : Q = ref ∘ σ := by
      funext i
      fin_cases i <;> norm_num [σ,Equiv.swap_apply_def] <;> assumption
    rw [e,Set.range_comp,σ.surjective.range_eq,Set.image_univ]
  · exact False.elim (d (l.trans r.symm))

theorem to_same {P : Solid} (h : Exact P) : SameShape P := by
  obtain ⟨σ,a,b,c,l,r,w⟩ := h
  let t : ℝ := √(12*theta^2)
  have p : 0 < t := Real.sqrt_pos.mpr (by linarith only [Trap.theta_sq.1])
  have k : t^2 = 12*theta^2 := Real.sq_sqrt (by positivity)
  let S : Solid := fun i => t • P (σ i)
  have edgeS {i j : Vertex} {x : ℝ} (h : edge P σ i j x) :
      dist (S i) (S j)^2 = x := by
    rw [show S i=t • P (σ i) from rfl,show S j=t • P (σ j) from rfl,
      dist_smul₀,Real.norm_eq_abs,abs_of_pos p,mul_pow,k]
    exact h
  have equator (i j : Vertex) (h : edge P σ i j (length i j)) :
      dist (S i) (S j) = dist (ref i) (ref j) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((edgeS h).trans (measured i j).symm)
  obtain ⟨f,e0,e1,e2⟩ := Polar.carry _ _ _ _ _ _
    (equator 1 0 a) (equator 2 0 b) (equator 2 1 c)
  let Q : Solid := fun i => f (S i)
  have refS (i : Fin 3) : ref i.castSucc.castSucc = f (S i.castSucc.castSucc) := by
    fin_cases i
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  have apices (j : Vertex)
      (g : ∀ i : Fin 3, edge P σ j i.castSucc.castSucc (6+3*theta^2)) :
      Q j = ref 3 ∨ Q j = ref 4 := by
    apply pole
    intro i
    rw [refS,show Q j=f (S j) from rfl,f.isometry.dist_eq]
    exact edgeS (g i)
  have ne : Q 3 ≠ Q 4 := by
    intro eq
    have e := edgeS w
    rw [f.injective eq,dist_self] at e
    linarith only [e,Trap.theta_sq.1]
  refine ⟨t,f,p,?_⟩
  rw [ref_eq,unordered (Q:=Q) e0 e1 e2 (apices 3 l) (apices 4 r) ne]
  change Set.range ((fun i => f (t • P i)) ∘ σ) = _
  rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ]

theorem iff_same {P : Solid} (d : ∀ i j, dist (P i) (P j) ≤ 1)
    (att : ∃ i j, dist (P i) (P j) = 1) : Exact P ↔ SameShape P :=
  ⟨to_same,of_same d att⟩

#print axioms of_same
#print axioms to_same
#print axioms iff_same
end Five.ModelEdges
