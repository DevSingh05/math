import Std
noncomputable section
/-!
Integer-scaled finite step behind Spectrum §2–3. Each bin has
multiplicity r; e bounds the modulus of its residual, with the
main term at most T/2. Remove a bin iff r > T.
-/
namespace Steps.Pruning

abbrev Bin := Nat × Nat

def removed (T : Nat) : List Bin → Nat
  | [] => 0
  | (r,_) :: xs => (if T < r then r else 0) + removed T xs

def energy : List Bin → Nat
  | [] => 0
  | (_,e) :: xs => e*e + energy xs

theorem charge (r e T : Nat) (h : 2*r ≤ T + 2*e) :
    T * (if T < r then r else 0) ≤ 4 * (e*e) := by
  split
  next ht =>
    have hr : r ≤ 2*e := by omega
    have hs : T ≤ 2*e := by omega
    have hmul := Nat.mul_le_mul hs hr
    rw [Nat.mul_mul_mul_comm 2 e 2 e] at hmul
    exact hmul
  next => simp

theorem total_charge (T : Nat) (xs : List Bin)
    (h : ∀ u ∈ xs, 2*u.1 ≤ T + 2*u.2) :
    T * removed T xs ≤ 4 * energy xs := by
  induction xs with
  | nil => simp [removed, energy]
  | cons u us ih =>
    rcases u with ⟨r,e⟩
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hu := charge r e T (h (r,e) (by simp))
    simp only [removed, energy, Nat.mul_add]
    exact Nat.add_le_add hu hi

def loss : List (Nat × List Bin) → Nat
  | [] => 0
  | (t,xs)::ys => removed t xs + loss ys

def capacity : List (Nat × List Bin) → Nat
  | [] => 0
  | (t,xs)::ys => (4*energy xs)/t + capacity ys

theorem loss_le (ys : List (Nat × List Bin))
    (h : ∀ a ∈ ys, 0 < a.1 ∧ ∀ u ∈ a.2, 2*u.1 ≤ a.1 + 2*u.2) :
    loss ys ≤ capacity ys := by
  induction ys with
  | nil => simp [loss, capacity]
  | cons a ys ih =>
    rcases a with ⟨t,xs⟩
    have hh := h (t,xs) (by simp)
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hu := total_charge t xs hh.2
    rw [Nat.mul_comm] at hu
    have hq : removed t xs ≤ (4*energy xs)/t := (Nat.le_div_iff_mul_le hh.1).mpr hu
    exact Nat.add_le_add hq hi

#print axioms charge
#print axioms total_charge
#print axioms loss_le
end Steps.Pruning
end
