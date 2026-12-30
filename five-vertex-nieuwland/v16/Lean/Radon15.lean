import Chord15Sharp
/-! A sign choice for the normalized relation of five extreme points.
A zero coefficient is permitted, so this includes quadrangular pyramids. -/
noncomputable section
namespace Five.Radon15
open Tetra FourVertex Radon5 Passage5
open scoped RealInnerProductSpace
set_option maxHeartbeats 4300000
set_option maxRecDepth 32000
variable {P : Solid} {r : Radon5.Data}

lemma exists_pos (h : Relation P r) : ∃ i, 0<r i := by
  by_contra! no
  have q : ∑ i, |r i| = -∑ i,r i := by
    simp_rw [abs_of_nonpos (no _),Finset.sum_neg_distrib]
  linarith only [q,h.norm,h.mass]

lemma sides (h : Relation P r) (e : Extreme P) :
    ∃ i j, i ≠ j ∧ 0 < r i ∧ 0 < r j := by
  obtain ⟨i,b⟩ := exists_pos h
  by_contra! bad
  exact no_single h e i b (fun j z => bad i j z.symm b)

lemma split (h : Relation P r) (e : Extreme P) :
    ∃ s, Relation P s ∧ ∃ i j, i ≠ j ∧ 0 < s i ∧ 0 < s j ∧
      ∀ k, k ≠ i → k ≠ j → s k ≤ 0 := by
  obtain ⟨a,b,ab,pa,pb⟩ := sides h e
  obtain ⟨c,d,cd,nc,nd⟩ := sides h.neg e
  simp only [Pi.neg_apply,neg_pos] at nc nd
  rcases Radon5.bools (fun i => decide (0<r i)) with (all|none)|⟨i,k⟩|⟨i,j,ne,sa,rest⟩
  · exact False.elim (nc.not_gt (of_decide_eq_true (all c)))
  · exact False.elim (pa.not_ge (by simpa using none a))
  · by_cases u : 0<r i
    · have v (l) (p : 0<r l) : l=i := by
        by_contra z
        have := k l z
        simp [p,u] at this
      exact False.elim (ab ((v a pa).trans (v b pb).symm))
    have v (l) (p : r l<0) : l=i := by
      by_contra z
      have := k l z
      simp [p.not_gt,u] at this
    exact False.elim (cd ((v c nc).trans (v d nd).symm))
  by_cases u : 0<r i
  · refine ⟨r,h,i,j,ne,u,by simpa [u] using sa,fun l l1 l2 => ?_⟩
    simpa [u] using rest l l1 l2
  have v (l) (p : r l<0) : l=i ∨ l=j := by
    by_contra! z
    have := rest l z.1 z.2
    simp [p.not_gt,u] at this
  have g : r i<0 ∧ r j<0 := by
    rcases v c nc with w|w <;> rcases v d nd with z|z <;> subst c <;> subst d <;> tauto
  refine ⟨-r,h.neg,i,j,ne,by simpa using g.1,by simpa using g.2,fun l l1 l2 => ?_⟩
  have w : 0<r l := by simpa [u] using rest l l1 l2
  simp [w.le]

structure Mark (P : Solid) (s : Radon5.Data) : Prop extends Relation P s where
  first : 0<s 3
  last : 0<s 4
  rest : ∀ k, k ≠ 3 → k ≠ 4 → s k ≤ 0

lemma reorder (h : Relation P r) (σ : Equiv.Perm Vertex) :
    Relation (P ∘ σ) (r ∘ σ) := by
  constructor
  · exact (Equiv.sum_comp σ _).trans h.mass
  · exact (Equiv.sum_comp σ (fun j => r j • P j)).trans h.disp
  exact (Equiv.sum_comp σ (fun j => |r j|)).trans h.norm

lemma mark (P : Solid) (e : Extreme P) :
    ∃ (σ : Equiv.Perm Vertex) (s : Radon5.Data), Mark (P ∘ σ) s := by
  obtain ⟨w,x⟩ := Radon5.find P
  obtain ⟨s,h,i,j,ne,f,g,r⟩ := split x e
  let u := Equiv.swap 3 i
  let v := Equiv.swap 4 (u.symm j)
  let σ := v.trans u
  have a : σ 3=i := by
    have z : (3:Vertex)≠u.symm j := by
      intro p
      have q := congrArg u p
      rw [Equiv.apply_symm_apply,show u 3=i from Equiv.swap_apply_left _ _] at q
      exact ne q
    change u (v 3)=i
    rw [show v 3=3 from Equiv.swap_apply_of_ne_of_ne (by decide) z]
    exact Equiv.swap_apply_left _ _
  have b : σ 4=j := by simp [σ,v]
  refine ⟨σ,s ∘ σ,reorder h σ,by simpa [a],by simpa [b],?_⟩
  intro k h3 h4
  apply r
  · rw [←a];exact σ.injective.ne h3
  rw [←b];exact σ.injective.ne h4
#print axioms mark
end Five.Radon15
