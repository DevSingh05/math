import Mathlib.Tactic

/-! Exact two-point increases extracted from a single score path.
Adjacent indices in the score path are one full reading apart. -/
open Finset
namespace LastLevels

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

theorem chain (y : ℕ → ℤ)
    (step : ∀ j, y (j+1)-y j = -2 ∨ y (j+1)-y j = 0 ∨ y (j+1)-y j = 2)
    {m k : ℕ} {t : ℤ} (lo : y 0 ≤ t) (hi : t+2*k ≤ y m) (par : (t-y 0)%2 = 0) :
    ∃ a : Fin k → ℕ, StrictMono a ∧ ∀ i, a i < m ∧ y (a i) = t+2*(i.val:ℤ) ∧
      ∀ j, a i < j → j ≤ m → y (a i) < y j := by
  have ex (i : Fin k) : ∃ a < m, y a = t+2*(i.val:ℤ) ∧
      ∀ j, a < j → j ≤ m → t+2*(i.val:ℤ) < y j :=
    final_crossing y step (by omega) (by omega) (by omega)
  choose a ha hb hc using ex
  refine ⟨a,?_,fun i => ⟨ha i,hb i, by rw [hb i]; exact hc i⟩⟩
  intro i j hij
  have hlt : i.val < j.val := hij
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · exact h
  · have g := congrArg y h
    rw [hb i,hb j] at g
    omega
  · have g := hc j (a i) h (ha i).le
    rw [hb i] at g
    omega

theorem low_point (x : ℕ → ℤ) (l h a : ℕ) (D : ℤ)
    (bound : ∀ s, ∑ j ∈ range h, x (s+j) ≤ D)
    (long : (l:ℤ)*D < h) :
    ∃ i ∈ range h, (∑ j ∈ range l, x (a+i+j)) ≤ 0 := by
  by_contra! fail
  have low := sum_le_sum (s := range h)
    (f := fun _ => (1:ℤ)) (g := fun i => ∑ j ∈ range l, x (a+i+j))
    (fun i hi => show 1 ≤ ∑ j ∈ range l, x (a+i+j) from by have := fail i hi; omega)
  rw [sum_comm (s := range h) (t := range l)] at low
  have high := sum_le_sum (s := range l)
    (f := fun j => ∑ i ∈ range h, x (a+i+j)) (g := fun _ => D)
    (fun j _ => by simp_rw [show ∀ i : ℕ, a+i+j = a+j+i from fun _ => by omega]
                   exact bound (a+j))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at low high
  exact long.not_ge (low.trans high)

#print axioms slide
#print axioms increment
#print axioms even_changes
#print axioms final_crossing
#print axioms chain
#print axioms low_point
end LastLevels
