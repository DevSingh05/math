import Mathlib.Tactic
import Mathlib.Combinatorics.SetFamily.Shatter

/-! Finite parts of the argument for prescribing signs of unaltered sums. -/

namespace Intact
open Finset

variable {α : Type*} [DecidableEq α]

/-- Lower endpoints of edges in coordinate i. -/
def pairs (i : α) (F : Finset (Finset α)) :=
  F.memberSubfamily i ∩ F.nonMemberSubfamily i

/-- Edges in the allowed directions. -/
def edges (U : Finset α) (F : Finset (Finset α)) :=
  ∑ i ∈ U, (pairs i F).card

theorem edgeUnion (U : Finset α) (A B : Finset (Finset α)) :
    edges U A + edges U B ≤ edges U (A ∪ B) + edges U (A ∩ B) := by
  unfold edges
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add
  · apply card_le_card
    intro x
    simp only [pairs, mem_inter, mem_union, mem_memberSubfamily, mem_nonMemberSubfamily]
    tauto
  · apply card_le_card
    intro x
    simp only [pairs, mem_inter, mem_memberSubfamily, mem_nonMemberSubfamily]
    tauto

theorem edgeSplit (U : Finset α) {a : α} (ha : a ∉ U) (F : Finset (Finset α)) :
    edges (insert a U) F = (pairs a F).card + (edges U (F.memberSubfamily a) +
      edges U (F.nonMemberSubfamily a)) := by
  unfold edges
  rw [sum_insert ha, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h : a ≠ i := ne_of_mem_of_not_mem hi ha |>.symm
  have e : (pairs i F).memberSubfamily a = pairs i (F.memberSubfamily a) := by
    ext x
    simp only [pairs, mem_memberSubfamily, mem_nonMemberSubfamily, mem_inter, mem_insert,
      insert_comm a i, h, Ne.symm h]
    tauto
  have f : (pairs i F).nonMemberSubfamily a = pairs i (F.nonMemberSubfamily a) := by
    ext x
    simp only [pairs, mem_memberSubfamily, mem_nonMemberSubfamily, mem_inter, mem_insert, h]
    tauto
  rw [← e, ← f, card_memberSubfamily_add_card_nonMemberSubfamily]

/-- Every set of coordinates shattered by the intersection extends by a. -/
theorem appendBit {a : α} {F : Finset (Finset α)} {s : Finset α}
    (hs : (pairs a F).Shatters s) : F.Shatters (insert a s) := by
  intro t ht
  rw [subset_insert_iff] at ht
  obtain ⟨u, hu, eq⟩ := hs ht
  obtain ⟨hm,hn⟩ := mem_inter.mp hu
  by_cases ha : a ∈ t
  · refine ⟨insert a u, (mem_memberSubfamily.mp hm).1, ?_⟩
    rw [← insert_inter_distrib, eq, insert_erase ha]
  · obtain ⟨huf,hau⟩ := mem_nonMemberSubfamily.mp hn
    exact ⟨u, huf, by rwa [insert_inter_of_notMem hau, eq, erase_eq_self]⟩

/-- The number of cube edges per vertex cannot exceed the shattering dimension. -/
theorem edgeDimension (U : Finset α) (F : Finset (Finset α)) (d : ℕ)
    (h : ∀ s ⊆ U, F.Shatters s → s.card ≤ d) : edges U F ≤ d * F.card := by
  induction U using Finset.induction_on generalizing F d with
  | empty => simp [edges]
  | @insert a U ha ih =>
    let A := F.memberSubfamily a
    let B := F.nonMemberSubfamily a
    have hu : edges U (A ∪ B) ≤ d * (A ∪ B).card := by
      apply ih
      intro s hU hs
      have has : a ∉ s := fun hh => ha (hU hh)
      apply h s (hU.trans (subset_insert _ _))
      intro t ht
      obtain ⟨v,hv,eq⟩ := hs ht
      rcases mem_union.mp hv with hv | hv
      · exact ⟨insert a v, (mem_memberSubfamily.mp hv).1, by rwa [inter_insert_of_notMem has]⟩
      · exact ⟨v, (mem_nonMemberSubfamily.mp hv).1, eq⟩
    have hv : ∀ s ⊆ U, (A ∩ B).Shatters s → s.card + 1 ≤ d := by
      intro s hU hs
      have has : a ∉ s := fun hh => ha (hU hh)
      have hh := h (insert a s) (insert_subset_insert a hU) (appendBit hs)
      rwa [card_insert_of_notMem has] at hh
    have hi : (A ∩ B).card + edges U (A ∩ B) ≤ d * (A ∩ B).card := by
      by_cases hp : (A ∩ B).Nonempty
      · have hd := hv ∅ (empty_subset _) (shatters_empty.mpr hp)
        have he := ih (A ∩ B) (d-1) (by
          intro s hU hs
          have := hv s hU hs
          omega)
        have hmul : d * (A ∩ B).card = (d-1) * (A ∩ B).card + (A ∩ B).card := by
          rw [← Nat.succ_mul, show (d-1).succ = d by omega]
        omega
      · rw [not_nonempty_iff_eq_empty.mp hp]
        simp [edges, pairs, memberSubfamily, nonMemberSubfamily]
    have he := edgeUnion U A B
    have hc : F.card = (A ∪ B).card + (A ∩ B).card := by
      rw [card_union_add_card_inter]
      exact (card_memberSubfamily_add_card_nonMemberSubfamily a F).symm
    rw [edgeSplit U ha, hc, Nat.mul_add]
    change (A ∩ B).card + (edges U A + edges U B) ≤ _
    omega

theorem witness (U : Finset α) (F : Finset (Finset α)) (d : ℕ)
    (h : d * F.card < edges U F) :
    ∃ s ⊆ U, F.Shatters s ∧ d < s.card := by
  by_contra! nh
  exact (not_le.mpr h) (edgeDimension U F d nh)

end Intact
#print axioms Intact.witness

namespace Intact
open Finset

/-- Strong positive and negative masses pay for the first absolute moment. -/
theorem edgeCell {u v P N t w : ℝ} (hp : P ≤ u + t*w) (hn : N ≤ v + t*w) :
    P+N ≤ 2*min u v + |P-N| + 2*t*w := by
  rcases le_total u v with h|h
  · rw [min_eq_left h]
    linarith [neg_le_abs (P-N)]
  · rw [min_eq_right h]
    linarith [le_abs_self (P-N)]

/-- Total weight on the two-sign edges after conditioning on the other labels. -/
theorem weightedEdges {ι : Type*} (S : Finset ι) (P N u v w : ι → ℝ)
    (ρ k : ℝ) (hw : ∑ i ∈ S, w i = k)
    (hp : ∀ i ∈ S, P i ≤ u i + ρ/8*w i)
    (hn : ∀ i ∈ S, N i ≤ v i + ρ/8*w i)
    (ha : ρ*k ≤ ∑ i ∈ S, (P i + N i))
    (hb : ∑ i ∈ S, |P i-N i| ≤ ρ*k/4) :
    ρ*k/4 ≤ ∑ i ∈ S, min (u i) (v i) := by
  have hh := ha.trans (sum_le_sum fun i hi => edgeCell (hp i hi) (hn i hi))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hw] at hh
  linarith

/-- Integrality and the small area of the lifted rectangle force collinearity. -/
theorem smallDet {a b c e : ℤ} (t : ℝ)
    (ha : |(a : ℝ) * (b*t-e)| ≤ 1/4)
    (hb : |(b : ℝ) * (a*t-c)| ≤ 1/4) :
    (a : ℝ) * (b*t-e) - b * (a*t-c) = 0 := by
  have hh : (a : ℝ) * (b*t-e) - b * (a*t-c) = ↑(b*c-a*e) := by
    push_cast
    ring
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hl : (-1 : ℤ) < b*c-a*e := by
    exact_mod_cast (show (-1 : ℝ) < ↑(b*c-a*e) by linarith)
  have hr : b*c-a*e < (1 : ℤ) := by
    exact_mod_cast (show (↑(b*c-a*e) : ℝ) < 1 by linarith)
  rw [hh, show b*c-a*e = 0 by omega, Int.cast_zero]

/-- An upper cap on the full progression forces the opposite sum in the gaps. -/
theorem gaps {ι : Type*} (S : Finset ι) (f : ι → ℝ) (g B L : ℝ)
    (h : ∀ i ∈ S, L ≤ f i) (hcap : |g + ∑ i ∈ S, f i| ≤ B) :
    g ≤ B - (S.card : ℝ) * L := by
  have hh := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hh
  linarith [(abs_le.mp hcap).2]

end Intact
#print axioms Intact.weightedEdges
#print axioms Intact.smallDet
#print axioms Intact.gaps
