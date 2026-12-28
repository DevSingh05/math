import PatternPerm
import Mathlib.Data.Fin.Tuple.Sort

/-!
With four stochastic rows and at most six positive entries, there must
be at least two vertex images. Sorting the row supports exposes two
possibilities. A third vertex either repeats one already used or can
be normalized to the third basis vector. Without a third vertex, each
remaining row is supported on a pair.
-/

noncomputable section
namespace Tetra
namespace Patterns

def support (w : Row) := Finset.univ.filter fun i => 0 < w i

theorem count (W : I → Row) :
    (active W).card = ∑ i : I, (support (W i)).card := by
  simp only [active,support,Finset.card_filter,Fintype.sum_prod_type]

theorem vanishes {w : Row} (h : Bary w) (i : I) (hi : i ∉ support w) : w i = 0 := by
  have h₀ : ¬ 0 < w i := by simpa [support] using hi
  exact le_antisymm (not_lt.mp h₀) (h.1 i)

theorem support_sum {w : Row} (h : Bary w) : ∑ i ∈ support w, w i = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hn => vanishes h i hn)]
  exact h.2

theorem positive {w : Row} (h : Bary w) : 0 < (support w).card := by
  by_contra! hn
  have hm := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hh := support_sum h
  simp [hm] at hh

theorem single {w : Row} (h : Bary w) (h1 : (support w).card = 1) :
    ∃ i : I, ∀ j : I, w j = if j=i then 1 else 0 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
  have wi : w i = 1 := by simpa [hi] using support_sum h
  refine ⟨i,fun j => ?_⟩
  by_cases hji : j=i
  · simp [hji,wi]
  · rw [ite_eq_right hji]; exact vanishes h j (by simp [hi,hji])

theorem pair_sorted {w : Row} (h2 : (support w).card = 2) :
    ∃ i j : I, i<j ∧ support w = {i,j} := by
  obtain ⟨i,j,hij,eq⟩ := Finset.card_eq_two.mp h2
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,eq⟩
  · exact ⟨j,i,h,by rw [eq,Finset.pair_comm]⟩

theorem pair {w : Row} (h : Bary w) (h2 : (support w).card = 2) :
    ∃ (i j : I) (a : ℝ), i < j ∧ 0 ≤ a ∧ a ≤ 1 ∧ w = edgeRow i j a := by
  obtain ⟨i,j,hij,eq⟩ := pair_sorted h2
  have ws := support_sum h
  rw [eq,Finset.sum_pair hij.ne] at ws
  refine ⟨i,j,w i,hij,h.1 i,by linarith [h.1 j],?_⟩
  funext t
  by_cases hi : t=i
  · simp [edgeRow,hi]
  by_cases hj : t=j
  · rw [edgeRow,ite_eq_right hi,ite_eq_left hj,hj]; linarith
  rw [edgeRow,ite_eq_right hi,ite_eq_right hj]
  exact vanishes h t (by simp [eq,hi,hj])

theorem permute_bary {w : Row} (h : Bary w) (τ : Equiv.Perm I) :
    Bary (w ∘ τ) :=
  ⟨fun j => h.1 (τ j), (Equiv.sum_comp τ w).trans h.2⟩

theorem permute_count (w : Row) (τ : Equiv.Perm I) :
    (support (w ∘ τ)).card = (support w).card := by
  simp only [support,Finset.card_filter,Function.comp_apply]
  exact Equiv.sum_comp τ (fun i => if 0 < w i then 1 else 0)

theorem two {i j : I} (ne : i ≠ j) :
    ∃ τ : Equiv.Perm I, τ 0 = i ∧ τ 1 = j := by
  let σ := Equiv.swap (0:I) i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have g : 0 ≠ σ.symm j := by
    intro h
    have e := σ.eq_symm_apply.mp h
    exact ne (hσ.symm.trans e)
  refine ⟨σ * Equiv.swap 1 (σ.symm j),?_,?_⟩
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (by decide) g,hσ]
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

theorem three {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ τ : Equiv.Perm I, τ 0 = i ∧ τ 1 = j ∧ τ 2 = k := by
  obtain ⟨σ,hσ,hj⟩ := two ij
  have g : 0 ≠ σ.symm k := fun h => ik (hσ.symm.trans (σ.eq_symm_apply.mp h))
  have g' : 1 ≠ σ.symm k := fun h => jk (hj.symm.trans (σ.eq_symm_apply.mp h))
  refine ⟨σ * Equiv.swap 2 (σ.symm k),?_,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (by decide) g,hσ]
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (by decide) g',hj]
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

theorem duplicate {W : I → Row} {u v : Row}
    (hw : stochastic W) (growth : grows W u v) {i j : I} (ne : i ≠ j) (h : W i = W j) :
    ∃ U x y, stochastic U ∧ U 0 = U 1 ∧ grows U x y := by
  obtain ⟨σ,h0,h1⟩ := two ne
  exact ⟨W ∘ σ, u,v,fun t => hw _,by simp [h0,h1,h],
    permute_grows growth σ (Equiv.refl _)⟩

theorem changeCol {w : Row} {i r : I}
    (hw : ∀ j : I, w j = if j=i then 1 else 0)
    {τ : Equiv.Perm I} (ht : τ r = i) :
    (w ∘ τ) = fun k => if k=r then 1 else 0 := by
  funext k
  simp only [Function.comp_apply,hw,← ht,τ.injective.eq_iff]
end Patterns
open Patterns
set_option maxHeartbeats 1600000

theorem patterns (W : I → Row) (u v : Row) (hw : stochastic W)
    (small : (active W).card ≤ 6) (growth : grows W u v) :
    (∃ U x y, stochastic U ∧ U 0 = U 1 ∧ grows U x y) ∨
    (∃ x y z : Row, grows ![![1,0,0,0],![0,1,0,0],![0,0,1,0],z] x y) ∨
    (∃ (x y : Row) (a b : ℝ) (i j k l : I),
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ i < j ∧ k < l ∧
      grows ![![1,0,0,0],![0,1,0,0],edgeRow i j a,edgeRow k l b] x y) := by
  let f : I → ℕ := fun i => (support (W i)).card
  let σ := Tuple.sort f
  let V := W ∘ σ
  have hv : stochastic V := fun i => hw (σ i)
  have gv : grows V u v := permute_grows growth σ (Equiv.refl _)
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have cmp (i j : I) (lt : i < j) :
      (support (V i)).card ≤ (support (V j)).card := mono lt.le
  have c01 := cmp 0 1 (by decide)
  have c12 := cmp 1 2 (by decide)
  have c23 := cmp 2 3 (by decide)
  have c0 := positive (hv 0)
  have total : (support (V 0)).card + (support (V 1)).card +
      (support (V 2)).card + (support (V 3)).card ≤ 6 := by
    rw [Patterns.count] at small
    have sum : (∑ i, f (σ i)) ≤ 6 := (Equiv.sum_comp σ f).le.trans small
    rw [Fin.sum_univ_four] at sum
    exact sum
  obtain ⟨i,hi⟩ := single (hv 0) (by omega)
  obtain ⟨j,hj⟩ := single (hv 1) (by omega)
  by_cases ij : i=j
  · left
    apply duplicate hv gv (by decide : (0:I) ≠ 1)
    funext t
    rw [hi,hj,ij]
  by_cases c2 : (support (V 2)).card = 1
  · obtain ⟨k,hk⟩ := single (hv 2) c2
    by_cases ik : i=k
    · left
      apply duplicate hv gv (by decide : (0:I) ≠ 2)
      funext t
      rw [hi,hk,ik]
    by_cases jk : j=k
    · left
      apply duplicate hv gv (by decide : (1:I) ≠ 2)
      funext t
      rw [hj,hk,jk]
    obtain ⟨τ,e0,e1,e2⟩ := three ij ik jk
    have r0 : V 0 ∘ τ = ![1,0,0,0] := by
      rw [changeCol hi e0]
      funext t; fin_cases t <;> rfl
    have r1 : V 1 ∘ τ = ![0,1,0,0] := by
      rw [changeCol hj e1]
      funext t; fin_cases t <;> rfl
    have r2 : V 2 ∘ τ = ![0,0,1,0] := by
      rw [changeCol hk e2]
      funext t; fin_cases t <;> rfl
    right; left
    refine ⟨u ∘ τ,v ∘ τ,V 3 ∘ τ,?_⟩
    have eq : (fun t => V t ∘ τ) = ![![1,0,0,0],![0,1,0,0],![0,0,1,0],V 3 ∘ τ] := by
      funext t
      fin_cases t
      · exact r0
      · exact r1
      · exact r2
      · rfl
    rw [← eq]
    exact permute_grows gv (Equiv.refl _) τ
  · obtain ⟨τ,e0,e1⟩ := two ij
    have r0 : V 0 ∘ τ = ![1,0,0,0] := by
      rw [changeCol hi e0]
      funext t; fin_cases t <;> rfl
    have r1 : V 1 ∘ τ = ![0,1,0,0] := by
      rw [changeCol hj e1]
      funext t; fin_cases t <;> rfl
    obtain ⟨a,b,p,ab,p0,p1,r2⟩ := pair (permute_bary (hv 2) τ)
      (by rw [permute_count]; omega)
    obtain ⟨c,d,q,cd,q0,q1,r3⟩ := pair (permute_bary (hv 3) τ)
      (by rw [permute_count]; omega)
    right; right
    refine ⟨u ∘ τ,v ∘ τ,p,q,a,b,c,d,p0,p1,q0,q1,ab,cd,?_⟩
    have eq : (fun t => V t ∘ τ) =
        ![![1,0,0,0],![0,1,0,0],edgeRow a b p,edgeRow c d q] := by
      funext t
      fin_cases t
      · exact r0
      · exact r1
      · exact r2
      · exact r3
    rw [← eq]
    exact permute_grows gv (Equiv.refl _) τ

#print axioms patterns
end Tetra
