import Mathlib.Tactic

/-! Direct evaluation of two intact sums in the fourth word.
The four half-lengths are 2, 16, 384 and 18432.
Indexing starts at zero. -/
namespace ConcreteRow

def sign (i : ℕ) : ℤ :=
  if (i/2+i/16+i/384+i/18432)%2 = 0 then 1 else -1

def score (a d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => score a d n + sign (a+n*d)

theorem score_eq (a d n : ℕ) :
    score a d n = ∑ j ∈ Finset.range n, sign (a+j*d) := by
  induction n with
  | zero => simp [score]
  | succ n ih => rw [score, ih, Finset.sum_range_succ]

theorem internal : 9358 + 767 * 23 = 26999 ∧ 26999 < 36864 := by decide

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem first_sum : score 20 23 768 = 0 := by decide +kernel
theorem last_sum : score 9358 23 768 = -298 := by decide +kernel

theorem ratio : (62:ℝ)*Real.sqrt 23 < |(score 9358 23 768:ℝ)| := by
  rw [last_sum]
  norm_num
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 23 by norm_num)]

#print axioms score_eq
#print axioms internal
#print axioms first_sum
#print axioms last_sum
#print axioms ratio
open Finset


/-- A single slide replaces one sign by another. -/
theorem slide (x : ℕ → ℤ) (a l : ℕ) :
    (∑ j ∈ range l, x (a+1+j)) - (∑ j ∈ range l, x (a+j)) = x (a+l) - x a := by
  rw [← sum_sub_distrib]
  simp_rw [show ∀ j : ℕ, a+1+j = a+(j+1) from fun _ => by omega]
  exact sum_range_sub (fun j => x (a+j)) l

theorem increment (x : ℕ → ℤ) (a l : ℕ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) :
    let y := fun i => ∑ j ∈ range l, x (i+j)
    y (a+1) - y a = -2 ∨ y (a+1) - y a = 0 ∨ y (a+1) - y a = 2 := by
  dsimp only
  rw [slide]
  have h := hx a
  have g := hx (a+l)
  omega

theorem even_changes (y : ℕ → ℤ)
    (step : ∀ j, y (j+1)-y j = -2 ∨ y (j+1)-y j = 0 ∨ y (j+1)-y j = 2)
    (n : ℕ) : (y n - y 0) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step n
    omega

theorem final_crossing (y : ℕ → ℤ)
    (step : ∀ j, y (j+1)-y j = -2 ∨ y (j+1)-y j = 0 ∨ y (j+1)-y j = 2)
    {m : ℕ} {t : ℤ} (lo : y 0 ≤ t) (hi : t < y m) (par : (t-y 0)%2 = 0) :
    ∃ i < m, y i = t ∧ ∀ j, i < j → j ≤ m → t < y j := by
  let a := (range (m+1)).filter (fun i => y i ≤ t)
  have h : a.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),lo⟩⟩
  let i := a.max' h
  have hi' := mem_filter.mp (show i ∈ a from max'_mem _ h)
  have hb := mem_range.mp hi'.1
  have lt : i < m := by
    by_contra!
    have : i = m := by omega
    rw [this] at hi'
    omega
  have after (j : ℕ) (hij : i < j) (hjm : j ≤ m) : t < y j := by
    by_contra! fail
    have hj : j ∈ a := mem_filter.mpr ⟨mem_range.mpr (by omega),fail⟩
    exact hij.not_ge (le_max' a _ hj)
  have later := after (i+1) (by omega) (by omega)
  have parity := even_changes y step i
  have move := step i
  exact ⟨i,lt,by omega,after⟩


def blue (i : ℕ) : ℤ := -score (20+23*i) 23 768

theorem changes (i : ℕ) :
    blue (i+1)-blue i = -2 ∨ blue (i+1)-blue i = 0 ∨ blue (i+1)-blue i = 2 := by
  let x (k : ℕ) := -sign (20+23*k)
  have signs (k : ℕ) : x k = 1 ∨ x k = -1 := by
    unfold x sign
    split <;> simp
  have b (k : ℕ) : blue k = ∑ j ∈ range 768, x (k+j) := by
    rw [blue, score_eq, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold x
    rw [show 20+23*k+j*23 = 20+23*(k+j) by ring]
  rw [b (i+1),b i]
  exact increment x i 768 signs

theorem start_score : blue 0 = 0 := by
  change -score 20 23 768 = 0
  rw [first_sum, neg_zero]

theorem end_score : blue 406 = 298 := by
  change -score 9358 23 768 = 298
  rw [last_sum]
  norm_num

theorem whole_chain :
    ∃ a : Fin 150 → ℕ, StrictMono a ∧ ∀ i, a i ≤ 406 ∧ blue (a i) = 2*i.val ∧
      ∀ j, a i < j → j ≤ 406 → blue (a i) < blue j := by
  have ex (i : Fin 150) : ∃ n ≤ 406, blue n = 2*i.val ∧
      ∀ j, n < j → j ≤ 406 → (2:ℤ)*i.val < blue j := by
    by_cases h : i.val = 149
    · refine ⟨406,le_rfl,?_,fun j _ _ => by omega⟩
      rw [end_score, h]
      norm_num
    · obtain ⟨r,hr,he,hafter⟩ := final_crossing blue changes (m:=406) (t:=2*i.val)
        (by rw [start_score]; omega) (by rw [end_score]; omega) (by rw [start_score]; omega)
      exact ⟨r,hr.le,he,hafter⟩
  choose a ha hb hc using ex
  refine ⟨a,?_,fun i => ⟨ha i,hb i, by rw [hb i]; exact hc i⟩⟩
  intro i j hij
  have hlt : i.val < j.val := hij
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · exact h
  · have g := congrArg blue h
    rw [hb i,hb j] at g
    omega
  · have g := hc j (a i) h (ha i)
    rw [hb i] at g
    omega

#print axioms slide
#print axioms increment
#print axioms even_changes
#print axioms final_crossing
#print axioms changes
#print axioms start_score
#print axioms end_score
#print axioms whole_chain
end ConcreteRow
