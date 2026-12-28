import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One recurrent colour, chosen before any of the required finite configurations. -/
namespace Repeat
open Finset Combinatorics

def Rich {κ : Type} (C : ℕ → κ) (c : κ) : Prop :=
  ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι),
    ∀ (z : ι → Fin (k+1) → ℕ) (N : ℕ), ∃ (s : Finset ι), s.Nonempty ∧
    ∃ a ≥ N, ∀ j, C (a + ∑ i ∈ s, z i j) = c

theorem rich {κ : Type} [Fintype κ] (C : ℕ → κ) :
    ∃ c : κ, Rich C c := by
  classical
  by_contra! hc
  unfold Rich at hc
  push Not at hc
  choose k hk using hc
  let α := Σ c : κ, Fin (k c + 1)
  obtain ⟨ι, hι, HJ⟩ := Line.exists_mono_in_high_dimension α κ
  choose z N hz using fun c => hk c ι hι
  let w : ι → α → ℕ := fun i a => z a.1 i a.2
  let B := ∑ c, N c
  obtain ⟨l,c,hl⟩ := HJ (fun v => C (B + ∑ i, w i (v i)))
  let s : Finset ι := { i | l.idxFun i = none }
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := l.proper
    exact ⟨i, by simp [s,hi]⟩
  let v : α := ⟨c,0⟩
  let b := ∑ i ∈ sᶜ, w i (l v i)
  have hb : N c ≤ B+b := by
    have hx : N c ≤ B := single_le_sum (f:=N) (fun _ _ => Nat.zero_le _) (mem_univ c)
    exact hx.trans (Nat.le_add_right _ _)
  obtain ⟨j,hj⟩ := hz c s hs (B+b) hb
  apply hj
  specialize hl ⟨c,j⟩
  change C (B + ∑ i, w i (l ⟨c,j⟩ i)) = c at hl
  rw [← sum_add_sum_compl s] at hl
  have h₁ : ∑ i ∈ s, w i (l ⟨c,j⟩ i) = ∑ i ∈ s, z c i j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : l.idxFun i = none := (mem_filter.mp hi).2
    simp only [Line.coe_apply, hh, Option.getD_none]
    rfl
  have h₂ : ∑ i ∈ sᶜ, w i (l ⟨c,j⟩ i) = b := by
    refine sum_congr rfl fun i hi => ?_
    have hh : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists.mp hh
    simp [Line.coe_apply,← hu]
  rw [h₁,h₂,add_comm _ b,← add_assoc] at hl
  exact hl
end Repeat

namespace Repeat
open Finset

theorem arithmetic {κ : Type} {C : ℕ → κ} {c : κ} (hc : Rich C c) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), ∀ (z : ι → ℕ) (N L : ℕ), (∀ i, L < z i) →
      ∃ (s : Finset ι), s.Nonempty ∧ L < ∑ i ∈ s, z i ∧
        ∃ a ≥ N, ∀ j ≤ k, C (a+j*(∑ i ∈ s, z i)) = c := by
  classical
  obtain ⟨ι,hι,hr⟩ := hc k
  refine ⟨ι,hι,?_⟩
  intro z N L hl
  obtain ⟨s,hs,a,ha,hu⟩ := hr (fun i j => j.val * z i) N
  refine ⟨s,hs,?_,a,ha,?_⟩
  · obtain ⟨i,hi⟩ := hs
    exact (hl i).trans_le (single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) hi)
  · intro j hj
    rw [Finset.mul_sum]
    exact hu ⟨j,by omega⟩

def total (x : ℕ → ℤ) (a d n : ℕ) := ∑ j ∈ range n, x (a+j*d)
def Lift (x H : ℕ → ℤ) (d : ℕ) : Prop := ∀ a, H (a+d) = H a + x a

theorem path {x H : ℕ → ℤ} {d : ℕ} (hx : Lift x H d)
    (a i j : ℕ) (h : i ≤ j) :
    total x (a+i*d) d (j-i) = H (a+j*d) - H (a+i*d) := by
  have hs : ∀ b n, total x b d n = H (b+n*d) - H b := by
    intro b n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, sum_range_succ, Nat.succ_mul, ← Nat.add_assoc,hx]
      rw [total] at ih
      omega
  rw [hs, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h]

/-- Two nearby possible beginnings in a cell give two long blocks,
    each ending at its prescribed boundary in the next cell. -/
theorem two_blocks {x H : ℕ → ℤ} {a d s t h : ℕ} (hx : Lift x H d)
    {u v w : ℤ} (hn : s+t ≤ h)
    (hv : H (a+s*d) = v) (hw : H (a+(s+t)*d) = w)
    (hu' : H (a+h*d) = u) (hv' : H (a+(h+s)*d) = v) :
    total x (a+s*d) d (h-s) = u-v ∧
    total x (a+(s+t)*d) d (h-t) = v-w := by
  have hh := path hx a (s+t) (h+s) (by omega)
  rw [show h+s-(s+t) = h-t by omega, hw, hv'] at hh
  exact ⟨by rw [path hx a s h (by omega), hu', hv], hh⟩

theorem connectors {x H : ℕ → ℤ} {a d s t : ℕ} (hx : Lift x H d)
    {u v w : ℤ} (hu : H a = u) (hv : H (a+s*d) = v) (hw : H (a+(s+t)*d) = w) :
    total x a d s = v-u ∧ total x (a+s*d) d t = w-v ∧
    total x a d (s+t) = w-u ∧ total x (a+s*d) d 0 = 0 := by
  have h₁ := path hx a 0 s (by omega)
  have h₂ := path hx a s (s+t) (by omega)
  have h₃ := path hx a 0 (s+t) (by omega)
  simp [hu,hv,hw] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃,by simp [total]⟩

/-- The state of the height above the original offset is fixed every
    time the colouring returns to the specified atom. -/
theorem return_to_state {κ : Type} {C : ℕ → κ} {c : κ}
    {a b d h j K : ℕ} (hc : ∀ i ≤ K, C (a+i*h) = c)
    {H : ℕ → ℤ} {v : ℤ} (hu : ∀ n, C n = c → H (n+b) = v) (hj : j*d ≤ K) :
    H (a+b+j*h*d) = v := by
  rw [show a+b+j*h*d = a+j*d*h+b by ring]
  exact hu _ (hc _ hj)


theorem nearby {C δ : ℝ} {M : ℕ} (hn : 2*C < M*δ)
    {y : ℕ → ℝ} (hy : ∀ i ≤ M, -C ≤ y i ∧ y i ≤ C) :
    ∃ i < M, y (i+1) ≤ y i + δ := by
  by_contra! h
  have hb : ∀ i ≤ M, y 0 + i*δ ≤ y i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.cast_succ]
      linarith only [h i (by omega), ih (by omega)]
  linarith only [hb M le_rfl, (hy 0 (by omega)).1, (hy M le_rfl).2, hn]

theorem both_sides {y z v B δ : ℝ} (h : B + δ < v - y) (hc : z ≤ y + δ) :
    B < v - z := by linarith

end Repeat

namespace Repeat
open Finset

/-- If every interval of K+1 integers meets A, a nonempty common subset
    of rows makes all column sums land in one translate of A. -/
theorem syndetic {A : ℕ → Prop} {K : ℕ} (ha : ∀ a, ∃ j ≤ K, A (a+j)) (l : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), ∀ (z : ι → Fin (l+1) → ℕ) (N : ℕ),
      ∃ (s : Finset ι), s.Nonempty ∧ ∃ a ≥ N, ∀ j, A (a + ∑ i ∈ s, z i j) := by
  classical
  choose e he hA using ha
  let C : ℕ → Fin (K+1) := fun a => ⟨e a, Nat.lt_succ_of_le (he a)⟩
  obtain ⟨c,hc⟩ := rich C
  obtain ⟨ι,hι,hr⟩ := hc l
  refine ⟨ι,hι,?_⟩
  intro z N
  obtain ⟨s,hs,a,ha',hj⟩ := hr z N
  refine ⟨s,hs,a+c.val,by omega,?_⟩
  intro j
  have hv : e (a + ∑ i ∈ s, z i j) = c.val := congrArg Fin.val (hj j)
  rw [add_right_comm,← hv]
  exact hA _

/-- Use one proposed spacing for each cell, allowing a different
    spacing in every direction. Select the same rows in all directions. -/
theorem groups {A : ℕ → Prop} {K : ℕ} (ha : ∀ a, ∃ j ≤ K, A (a+j))
    (X k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), ∀ (z : ι → ℕ → ℕ → ℕ) (N : ℕ),
      ∃ (s : Finset ι), s.Nonempty ∧ ∃ a ≥ N, ∀ d ≤ X, ∀ j ≤ k,
        A (a+d*(∑ b ∈ range j, ∑ i ∈ s, z i d b)) := by
  classical
  obtain ⟨ι,hι,hr⟩ := syndetic ha (X*(k+1)+k)
  refine ⟨ι,hι,?_⟩
  intro z N
  let v : ι → Fin (X*(k+1)+k+1) → ℕ :=
    fun i p => (p.val / (k+1)) * ∑ b ∈ range (p.val % (k+1)), z i (p.val/(k+1)) b
  obtain ⟨s,hs,a,ha',hj⟩ := hr v N
  refine ⟨s,hs,a,ha',?_⟩
  intro d hd j hk
  have hp : j+d*(k+1) < X*(k+1)+k+1 := by
    have hm := Nat.mul_le_mul_right (k+1) hd
    omega
  specialize hj ⟨j+d*(k+1),hp⟩
  have he : (j+d*(k+1))/(k+1) = d := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hm : (j+d*(k+1))%(k+1) = j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [v,he,hm,← Finset.mul_sum] at hj
  rw [Finset.sum_comm] at hj
  exact hj

end Repeat
