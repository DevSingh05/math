import Lift19Order
/-! Moving a single target point at fixed longitudinal coordinate adds
the same nonnegative quantity to the squares of both incident lengths.
That change preserves the strict Gram comparison. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Tetra.Expansion Real
open Gram18 (Tri good form)
open Grid16 (length2)
open scoped RealInnerProductSpace
set_option maxRecDepth 36000
set_option maxHeartbeats 5700000

lemma nonnegative {z : Tri} (g : good z) (i : Fin 3) : 0<z i := by
  fin_cases i
  · have a := Gram18.positive g (x:=1) (y:= -1) (.inl one_ne_zero)
    change 0<z 0;linarith only [a]
  · simpa using Gram18.positive g (x:=0) (y:=1) (.inr one_ne_zero)
  simpa using Gram18.positive g (x:=1) (y:=0) (.inl one_ne_zero)

def raise (z : Tri) (i : Fin 3) (r : ℝ) : Tri := fun j => z j + if j=i then 0 else r

lemma add_equal {z : Tri} (g : good z) (i : Fin 3) {r : ℝ} (pr : 0≤r) :
    good (raise z i r) := by
  have eq : form (raise z i r)=form z+4*z i*r := by
    fin_cases i <;> norm_num [form,Fin.sum_univ_three,raise] <;> ring
  refine ⟨Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty,?_⟩
  · apply add_pos_of_pos_of_nonneg (nonnegative g _)
    split <;> simp [pr]
  rw [eq]
  exact add_pos_of_pos_of_nonneg g.2 (mul_nonneg (by have := nonnegative g i;positivity) pr)

lemma gain {A B C E : Space} (o : ⟪C-E,B-A⟫=0) (p : 0≤⟪A-E,B-A⟫) :
    ∃ r : ℝ, 0≤r ∧ ‖B-C‖^2=‖A-C‖^2+r ∧ ‖B-E‖^2=‖A-E‖^2+r := by
  refine ⟨‖B-A‖^2+2*⟪A-E,B-A⟫,by positivity,?_,?_⟩
  · rw [show B-C=(A-C)+(B-A) by abel,norm_add_sq_real]
    have q : ⟪A-C,B-A⟫=⟪A-E,B-A⟫ := by
      rw [show A-C=A-E-(C-E) by abel,inner_sub_left,o,sub_zero]
    rw [q];ring
  rw [show B-E=(A-E)+(B-A) by abel,norm_add_sq_real];ring

lemma update_good {a h d e t k r : ℝ} {X Y : Tri} (i : Fin 3) (pr : 0≤r)
    (m : Y=raise X i r) (g : good (difference a h d e t k X)) :
    good (difference a h d e t k Y) := by
  have q : difference a h d e t k Y =
      raise (difference a h d e t k X) i (length2 d e t*r) := by
    funext j
    simp only [m,difference,raise]
    split <;> ring
  rw [q]
  exact add_equal g i (by unfold length2;positivity)

def trip (A B C : Space) : Tri := ![‖C-B‖^2,‖C-A‖^2,‖B-A‖^2]
lemma trip_eq (W : Target) : sides W = trip (W 0) (W 1) (W 2) := by
  unfold sides Gram18.lengths trip
  rw [sub_sub_sub_cancel_right]

lemma first {A B C E : Space} (o : ⟪B-C,E-A⟫=0) (p : 0≤⟪A-C,E-A⟫) :
    ∃ r : ℝ, 0≤r ∧ trip E B C=raise (trip A B C) 0 r := by
  obtain ⟨r,k,g,u⟩ := gain o p
  rw [norm_sub_rev E B,norm_sub_rev A B] at g
  rw [norm_sub_rev E C,norm_sub_rev A C] at u
  refine ⟨r,k,?_⟩
  funext i;fin_cases i <;> norm_num [trip,raise,g,u]

lemma second {A B C E : Space} (o : ⟪A-C,E-B⟫=0) (p : 0≤⟪B-C,E-B⟫) :
    ∃ r : ℝ, 0≤r ∧ trip A E C=raise (trip A B C) 1 r := by
  obtain ⟨r,k,g,u⟩ := gain o p
  rw [norm_sub_rev E C,norm_sub_rev B C] at u
  refine ⟨r,k,?_⟩
  funext i;fin_cases i <;> norm_num [trip,raise,g,u]

lemma third {A B C E : Space} (o : ⟪A-B,E-C⟫=0) (p : 0≤⟪C-B,E-C⟫) :
    ∃ r : ℝ, 0≤r ∧ trip A B E=raise (trip A B C) 2 r := by
  obtain ⟨r,k,g,u⟩ := gain o p
  refine ⟨r,k,?_⟩
  funext i;fin_cases i <;> norm_num [trip,raise,g,u]
#print axioms add_equal
#print axioms update_good
end Five.Lift19
