import Mathlib.Tactic
namespace Trace
/-- Every partial sum, including both end cuts, lies in the interval. -/
def Inside (lo hi x : ℤ) : List ℤ → Prop
  | [] => lo ≤ x ∧ x ≤ hi
  | z :: l => lo ≤ x ∧ x ≤ hi ∧ Inside lo hi (x+z) l

variable {lo hi x : ℤ} {a b c : List ℤ}

theorem start (h : Inside lo hi x a) : lo ≤ x ∧ x ≤ hi := by
  cases a with
  | nil => exact h
  | cons _ _ => exact ⟨h.1,h.2.1⟩

theorem glue : Inside lo hi x (a ++ b) ↔
    Inside lo hi x a ∧ Inside lo hi (x+a.sum) b := by
  induction a generalizing x with
  | nil =>
    simp only [List.nil_append, List.sum_nil,add_zero]
    exact ⟨fun h => ⟨start h,h⟩, fun h => h.2⟩
  | cons z a ih =>
    simp only [List.cons_append,Inside,List.sum_cons,ih,add_assoc]
    tauto

theorem interval (h : Inside lo hi x (a++b++c)) :
    |b.sum| ≤ hi-lo := by
  rw [List.append_assoc,glue] at h
  have h₁ := start h.2
  have h₂ := start (glue.mp h.2).2
  rw [abs_le]
  omega

theorem safe_pair {t : ℤ} (hz : lo ≤ 0) (hu : 0 ≤ hi)
    (ht : lo ≤ t ∧ t ≤ hi) (h : Inside lo hi 0 a) :
    Inside lo hi 0 (t :: -t :: a) := by
  simp only [Inside,zero_add,add_neg_cancel]
  exact ⟨hz,hu,ht.1,ht.2,h⟩

theorem flip_sum (l : List ℤ) : (l.map fun z => -z).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons z l ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons]; ring

def undo (a : List ℤ) := a.reverse.map (fun z => -z)

theorem back (h : Inside lo hi x a) : Inside lo hi (x+a.sum) (undo a) := by
  induction a generalizing x with
  | nil => simpa [undo]
  | cons z a ih =>
    obtain ⟨h₁,h₂,h₃⟩ := h
    have h₀ := start h₃
    simp only [undo,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.sum_cons, ← add_assoc,glue]
    refine ⟨ih h₃,?_⟩
    simp only [flip_sum,List.sum_reverse,Inside]
    omega

def Rest (lo hi : ℤ) (a : List ℤ) := Inside lo hi 0 a ∧ a.sum = 0

theorem stage (h : Inside lo hi 0 a) : Rest lo hi (a++undo a) := by
  refine ⟨glue.mpr ⟨h,back h⟩,?_⟩
  unfold undo; rw [List.sum_append,flip_sum,List.sum_reverse,add_neg_cancel]

theorem stages (ha : Rest lo hi a) (hb : Rest lo hi b) :
    Rest lo hi (a++b) := by
  refine ⟨glue.mpr ⟨ha.1,?_⟩, by simp [ha.2,hb.2]⟩
  simpa [ha.2] using hb.1

theorem one_sign (h₀ : lo ≤ x) (ha : ∀ i ∈ a, 0 ≤ i)
    (hb : x+a.sum ≤ hi) : Inside lo hi x a := by
  induction a generalizing x with
  | nil => simp [Inside] at *; exact ⟨h₀,hb⟩
  | cons z a ih =>
    have hz := ha z (by simp)
    have hs : ∀ i ∈ a, 0 ≤ i := fun i hi' => ha i (List.mem_cons_of_mem z hi')
    have hl := List.sum_nonneg hs
    rw [List.sum_cons] at hb
    exact ⟨h₀,by omega,ih (by omega) hs (by omega)⟩

end Trace
