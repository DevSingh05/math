import GapTree

/-! A binary tree from valuations. The set selected is allowed to
depend on all splitting decisions. -/
namespace GapTree
open Finset
variable {D Ω : Type*}

def Highest (v : D → ℕ → ℕ) (P : Finset ℕ) (d e : D) (p : ℕ) : Prop :=
    p ∈ P ∧ v d p ≠ v e p ∧ ∀ q ∈ P, p < q → v d q = v e q

theorem valuation_split (s : Finset D) (P : Finset ℕ) (v : D → ℕ → ℕ)
    (hn : 1 < s.card)
    (hsep : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → ∃ p ∈ P, v d p ≠ v e p) :
    ∃ p : ℕ, ∃ A B : Finset D,
      A ⊂ s ∧ B ⊂ s ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ f : D → ℝ, ∑ d ∈ s, f d = (∑ d ∈ A, f d) + ∑ d ∈ B, f d) ∧
      (∀ d ∈ A, ∀ e ∈ B, Highest v P d e p) := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  obtain ⟨r,hr,he⟩ := hsep a ha b hb hab
  let T := P.filter fun p => ∃ d ∈ s, ∃ e ∈ s, v d p ≠ v e p
  have ht : T.Nonempty := ⟨r,mem_filter.mpr ⟨hr,a,ha,b,hb,he⟩⟩
  let p := T.max' ht
  obtain ⟨_,x,hx,y,hy,hxy⟩ := mem_filter.mp (T.max'_mem ht)
  let test (d : D) := v d p = v x p
  have hx' : test x := rfl
  have hy' : ¬ test y := Ne.symm hxy
  refine ⟨p,s.filter test,s.filter fun d => ¬test d,
    filter_ssubset.mpr ⟨y,hy,hy'⟩,filter_ssubset.mpr ⟨x,hx,not_not.mpr hx'⟩,
    ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩,⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩,
    fun f => (sum_filter_add_sum_filter_not s test f).symm,?_⟩
  intro d hd e he'
  obtain ⟨hd,hd'⟩ := mem_filter.mp hd
  obtain ⟨he,he''⟩ := mem_filter.mp he'
  refine ⟨(mem_filter.mp (T.max'_mem ht)).1,fun h => he'' (h.symm.trans hd'),?_⟩
  intro q hq hlt
  by_contra hne
  have htq : q ∈ T := mem_filter.mpr ⟨hq,d,hd,e,he,hne⟩
  exact (not_le.mpr hlt) (T.le_max' q htq)

theorem valuation_tree (s : Finset D) (P : Finset ℕ) (v : D → ℕ → ℕ)
    (w : D → ℝ) (cap : ℝ)
    (hs : s.Nonempty)
    (hsep : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → ∃ p ∈ P, v d p ≠ v e p)
    (hw : ∀ d ∈ s, 0 ≤ w d ∧ w d ≤ cap) :
    ∃ t : Tree ℕ, mass t = ∑ d ∈ s, w d ∧ peak t ≤ cap ∧
      ∀ (gap : ℕ → Bool) (f : D → ℝ),
        (∀ d ∈ s, f d ≤ w d) →
        (∀ d ∈ s, ∀ e ∈ s, ∀ p, Highest v P d e p → 0 < f d → 0 < f e → gap p = true) →
        ∑ d ∈ s, f d ≤ best gap t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : 1 < s.card
    · obtain ⟨p,A,B,hA,hB,hnA,hnB,hsum,hdiff⟩ := valuation_split s P v hn hsep
      have aux (u : Finset D) (hu : u ⊂ s) (hnu : u.Nonempty) :=
        ih u hu hnu (fun d hd e he => hsep d (hu.1 hd) e (hu.1 he))
          (fun d hd => hw d (hu.1 hd))
      obtain ⟨a,ha,hpa,hia⟩ := aux A hA hnA
      obtain ⟨b,hb,hpb,hib⟩ := aux B hB hnB
      refine ⟨.node p a b,?_,max_le hpa hpb,?_⟩
      · rw [mass,ha,hb,hsum]
      intro gap f hf hgap
      have h₁ := hia gap f (fun d hd => hf d (hA.1 hd))
        (fun d hd e he => hgap d (hA.1 hd) e (hA.1 he))
      have h₂ := hib gap f (fun d hd => hf d (hB.1 hd))
        (fun d hd e he => hgap d (hB.1 hd) e (hB.1 he))
      rw [hsum,best]
      split
      · exact add_le_add h₁ h₂
      · rename_i hx
        by_cases hh : ∃ d ∈ A, 0 < f d
        · obtain ⟨d,hd,hd'⟩ := hh
          have hbb : ∑ e ∈ B, f e ≤ 0 := sum_nonpos fun e he =>
            le_of_not_gt fun h => hx (hgap d (hA.1 hd) e (hB.1 he) p (hdiff d hd e he) hd' h)
          exact le_max_of_le_left ((add_le_of_nonpos_right hbb).trans h₁)
        · have haa : ∑ d ∈ A, f d ≤ 0 :=
            sum_nonpos fun d hd => le_of_not_gt fun h => hh ⟨d,hd,h⟩
          exact le_max_of_le_right ((add_le_of_nonpos_left haa).trans h₂)
    · obtain ⟨x,hx⟩ := hs
      have h1 : s = {x} := eq_singleton_iff_unique_mem.mpr
        ⟨hx,fun y hy => card_le_one.mp (not_lt.mp hn) y hy x hx⟩
      subst s
      refine ⟨.leaf (w x) (hw x hx).1,by simp [mass],(hw x hx).2,?_⟩
      exact fun _ _ hf _ => by simpa [best] using hf x hx


/-- A direct bound for the expected total charge on one divisor class.
Here the probabilities may describe an arbitrary finite distribution
on the set of patterns of gaps. -/
theorem valuation_bound (s : Finset D) (P : Finset ℕ) (v : D → ℕ → ℕ)
    (w : D → ℝ) (cap : ℝ)
    (hsep : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → ∃ p ∈ P, v d p ≠ v e p)
    (hw : ∀ d ∈ s, 0 ≤ w d ∧ w d ≤ cap)
    (hc : 0 ≤ cap)
    (W : Finset Ω) (μ : Ω → ℝ) (gap : Ω → ℕ → Bool)
    (δ : ℝ) (hd : 0 ≤ δ)
    (rare : ∀ p, (∑ o ∈ W, if gap o p then μ o else 0) ≤ δ)
    (hm : ∀ o ∈ W, 0 ≤ μ o) (ht : ∑ o ∈ W, μ o = 1)
    (f : Ω → D → ℝ) (hf : ∀ o ∈ W, ∀ d ∈ s, f o d ≤ w d)
    (hi : ∀ o ∈ W, ∀ d ∈ s, ∀ e ∈ s, ∀ p, Highest v P d e p →
        0 < f o d → 0 < f o e → gap o p = true) :
    (∑ o ∈ W, μ o * ∑ d ∈ s, f o d) ≤ cap + δ * ∑ d ∈ s, w d := by
  by_cases h : s.Nonempty
  · obtain ⟨t,htm,htp,hs⟩ := valuation_tree s P v w cap h hsep hw
    apply le_trans _ ((expected_best W μ gap δ rare hm ht t).trans ?_)
    · exact sum_le_sum fun o ho =>
        mul_le_mul_of_nonneg_left (hs (gap o) (f o) (hf o ho) (hi o ho)) (hm o ho)
    · rw [htm]
      exact add_le_add htp (mul_le_mul_of_nonneg_left
        (sub_le_self _ (peak_nonneg t)) hd)
  · simp [not_nonempty_iff_eq_empty.mp h,hc]

/-- Sum the estimated charges over classes, allowing an outcome-dependent
choice of the class and a different set of good incidences at every outcome. -/
theorem total_charge {I : Type*} (C : Finset I)
    (s : I → Finset D) (P : Finset ℕ) (v : I → D → ℕ → ℕ)
    (w : I → D → ℝ) (cap : I → ℝ) (N : ℝ)
    (hsep : ∀ i ∈ C, ∀ d ∈ s i, ∀ e ∈ s i, d ≠ e → ∃ p ∈ P, v i d p ≠ v i e p)
    (hw : ∀ i ∈ C, ∀ d ∈ s i, 0 ≤ w i d ∧ w i d ≤ cap i)
    (hc : ∀ i ∈ C, 0 ≤ cap i)
    (W : Finset Ω) (μ : Ω → ℝ) (gap : Ω → ℕ → Bool)
    (δ : ℝ) (hd : 0 ≤ δ) (hsmall : 2*δ ≤ 1/4)
    (rare : ∀ p, (∑ o ∈ W, if gap o p then μ o else 0) ≤ δ)
    (hm : ∀ o ∈ W, 0 ≤ μ o) (ht : ∑ o ∈ W, μ o = 1)
    (f : I → Ω → D → ℝ) (hf : ∀ i ∈ C, ∀ o ∈ W, ∀ d ∈ s i, f i o d ≤ w i d)
    (hi : ∀ i ∈ C, ∀ o ∈ W, ∀ d ∈ s i, ∀ e ∈ s i, ∀ p, Highest (v i) P d e p →
        0 < f i o d → 0 < f i o e → gap o p = true)
    (norm : ∑ i ∈ C, ∑ d ∈ s i, w i d = 2*N)
    (charges : ∀ o ∈ W, N / 2 ≤ ∑ i ∈ C, ∑ d ∈ s i, f i o d) :
    N / 4 ≤ ∑ i ∈ C, cap i := by
  have hn : 0 ≤ N := by
    have hn' : 0 ≤ ∑ i ∈ C, ∑ d ∈ s i, w i d :=
      sum_nonneg (fun i hic => sum_nonneg fun d hs => (hw i hic d hs).1)
    linarith only [hn',norm]
  have hu : N / 2 ≤ ∑ i ∈ C, cap i + δ * (2*N) := by
    calc
      _ = ∑ o ∈ W, μ o * (N / 2) := by rw [← sum_mul,ht,one_mul]
      _ ≤ ∑ o ∈ W, μ o * ∑ i ∈ C, ∑ d ∈ s i, f i o d :=
        sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (charges o ho) (hm o ho)
      _ = ∑ i ∈ C, ∑ o ∈ W, μ o * ∑ d ∈ s i, f i o d := by
        rw [sum_comm (s := C) (t := W)]
        apply sum_congr rfl
        intro o _
        rw [mul_sum]
      _ ≤ ∑ i ∈ C, (cap i + δ * ∑ d ∈ s i, w i d) :=
        sum_le_sum fun i hic => valuation_bound (s i) P (v i) (w i) (cap i)
          (hsep i hic) (hw i hic) (hc i hic) W μ gap δ hd rare hm ht (f i) (hf i hic) (hi i hic)
      _ = _ := by rw [sum_add_distrib, ← mul_sum,norm]
  linarith only [hu,mul_le_mul_of_nonneg_right hsmall hn]

end GapTree

#print axioms GapTree.valuation_split
#print axioms GapTree.valuation_tree
#print axioms GapTree.valuation_bound
#print axioms GapTree.total_charge
