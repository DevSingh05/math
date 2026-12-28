import Divisors
import Infinity

/-! From bounded scores on finite initial lists to a single summable
budget. Each column has nonempty finite support. -/
namespace DivisorTest
open Finset
noncomputable section
variable {Q : Type*} [Countable Q] [DecidableEq Q]

theorem infinite_budget (s : ℕ → Finset Q) (a : Q → ℕ → ℝ) (L : ℝ)
    (hrow : ∀ q, ∃ d, q ∈ s d)
    (hcol : ∀ d, (s d).Nonempty)
    (hnz : ∀ q d, q ∈ s d → a q d ≠ 0)
    (hscore : ∀ n, ∀ p ∈ stdSimplex ℝ (↥(range (n+1))),
      Score (fun (q : ↥((range (n+1)).biUnion s)) (d : ↥(range (n+1))) =>
        a q.val d.val) p ^ 2 ≤ L) :
    ∃ β : Q → ℝ, (∀ q, 0 < β q) ∧ Summable β ∧ (∑' q, β q) ≤ L ∧
      ∀ d, ∑ q ∈ s d, (a q d)^2 / β q ≤ 1 := by
  classical
  apply exhaustion s a L
  · intro q
    obtain ⟨d,h⟩ := hrow q
    exact ⟨d,h,hnz q d h⟩
  intro n
  let E := range (n+1)
  let U := E.biUnion s
  let A (q : ↥U) (d : ↥E) := a q.val d.val
  have hd0 : 0 ∈ E := mem_range.mpr (by omega)
  have ho (d) (hd : d ∈ E) : s d ⊆ U :=
    fun _ h => mem_biUnion.mpr ⟨d,hd,h⟩
  have : Nonempty (↥E) := ⟨⟨0,hd0⟩⟩
  obtain ⟨q₀,hq₀⟩ := hcol 0
  have : Nonempty (↥U) := ⟨⟨q₀,ho 0 hd0 hq₀⟩⟩
  have ha (q : ↥U) : ∃ d, A q d ≠ 0 := by
    obtain ⟨d,hd,hq⟩ := mem_biUnion.mp q.property
    exact ⟨⟨d,hd⟩,hnz _ _ hq⟩
  obtain ⟨p,hp,b,hb,he⟩ := optimum A ha
  let B : Q → ℝ := fun q => if h : q ∈ U then b ⟨q,h⟩ else 0
  have hb' (q : ↥U) : B q.val = b q := by simp [B,q.property]
  have hn (q) : 0 ≤ B q := by
    by_cases h : q ∈ U
    · simpa [B,h] using (hb.1 ⟨q,h⟩).le
    · simp [B,h]
  refine ⟨B,hn,?_,?_⟩
  · intro V
    calc
      _ = ∑ q ∈ V ∩ U, B q := by
        symm
        apply sum_subset inter_subset_left
        intro q hq h
        have hu : q ∉ U := fun hu => h (mem_inter.mpr ⟨hq,hu⟩)
        simp [B,hu]
      _ ≤ ∑ q ∈ U, B q :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right (fun q _ _ => hn q)
      _ = ∑ q : ↥U, b q := by
        rw [← sum_attach U B]
        exact sum_congr rfl (fun q _ => hb' q)
      _ = Score A p ^ 2 := he.symm
      _ ≤ L := hscore n p hp
  · intro d hd
    have hde : d ∈ E := mem_range.mpr (by omega)
    constructor
    · intro q hq
      have hu := ho d hde hq
      simpa [B,hu] using hb.1 ⟨q,hu⟩
    calc
      _ ≤ ∑ q ∈ U, (a q d)^2 / B q :=
        sum_le_sum_of_subset_of_nonneg (ho d hde)
          (fun q _ _ => div_nonneg (sq_nonneg _) (hn q))
      _ = ∑ q : ↥U, (A q ⟨d,hde⟩)^2 / b q := by
        rw [← sum_attach U (fun q => (a q d)^2 / B q)]
        apply sum_congr rfl
        intro q _
        rw [hb' q]
      _ ≤ 1 := hb.2 ⟨d,hde⟩

#print axioms infinite_budget

omit [Countable Q] in
theorem infinite_weak (s : ℕ → Finset Q) (a : Q → ℕ → ℝ)
    (hzero : ∀ q d, q ∉ s d → a q d = 0)
    (β : Q → ℝ) (hp : ∀ q, 0 < β q) (hs : Summable β)
    (ht : ∀ d, ∑ q ∈ s d, (a q d)^2 / β q ≤ 1)
    (n : ℕ) (p : ↥(range (n+1)) → ℝ) (hp' : p ∈ stdSimplex ℝ (↥(range (n+1)))) :
    Score (fun (q : ↥((range (n+1)).biUnion s)) (d : ↥(range (n+1))) =>
        a q.val d.val) p ^ 2 ≤ ∑' q, β q := by
  let E := range (n+1)
  let U := E.biUnion s
  let A (q : ↥U) (d : ↥E) := a q.val d.val
  let B (q : ↥U) := β q.val
  have hf : Feasible A B := by
    refine ⟨fun q => hp q.val, ?_⟩
    intro d
    calc
      _ = ∑ q ∈ U, (a q d.val)^2 / β q :=
        sum_attach U (fun q => (a q d.val)^2 / β q)
      _ = ∑ q ∈ s d.val, (a q d.val)^2 / β q := by
        symm
        apply sum_subset (fun q h => mem_biUnion.mpr ⟨d.val,d.property,h⟩)
        intro q _ h
        simp [hzero q d.val h]
      _ ≤ 1 := ht d.val
  calc
    _ ≤ ∑ q : ↥U, B q := weak A p hp' B hf
    _ = ∑ q ∈ U, β q := sum_attach U β
    _ ≤ ∑' q, β q := hs.sum_le_tsum U (fun q _ => (hp q).le)

#print axioms infinite_weak
end
end DivisorTest
