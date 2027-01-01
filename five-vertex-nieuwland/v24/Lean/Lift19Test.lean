import Lift19Blend
/-! Once a blended triangle has been chosen, the side test uses
only the five coordinates of the coarse chart. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Gram18 (Tri Order axis good)
open Grid16 (trial tpos length2)
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000

lemma side (Z : Target) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ‖Z j-Z i‖^2 = sides Z k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | norm_num [sides,Gram18.lengths,sub_sub_sub_cancel_right]
  all_goals rw [norm_sub_rev]

lemma permute (Z : Target) (σ : Order) : sides (Z ∘ σ) = sides Z ∘ σ := by
  funext i
  fin_cases i
  · change ‖(Z (σ 2)-Z (σ 0))-(Z (σ 1)-Z (σ 0))‖^2 = sides Z (σ 0)
    rw [sub_sub_sub_cancel_right]
    apply side <;> exact σ.injective.ne (by decide)
  · change ‖Z (σ 2)-Z (σ 0)‖^2=sides Z (σ 1)
    apply side <;> exact σ.injective.ne (by decide)
  change ‖Z (σ 1)-Z (σ 0)‖^2=sides Z (σ 2)
  apply side <;> exact σ.injective.ne (by decide)

def reaches (a h d e t s l : ℝ) (b : Choice) (σ : Order) :=
  good (difference a h d e t (s^2) (target a h d e t l b ∘ σ))

def wins (a h d e t : ℝ) :=
  ∃ l : ℝ, 0≤l ∧ l≤1 ∧ ∃ b σ, reaches a h d e t trial l b σ

variable {a h x y u p q v l s : ℝ}
theorem realize (m : Cross a h x y u p q v) (ps : 0<s) (pl : 0≤l) (tl : l≤1)
    {b : Choice} {σ : Order} (g : reaches a h (p-x) (q-y) (u+v) s l b σ) :
    opens (family a h x y u p q v) s := by
  let P := family a h x y u p q v
  let Z := move P a h l b
  apply expand (W:=Z ∘ σ) m ps (fun i => valid a h x y u p q v b pl tl (σ i))
  have eq : P 4-P 3=axis (p-x) (q-y) (u+v) := Tilt18.pole_eq _ _ _ _ _ _ _ _
  rw [permute,show sides Z = target a h (p-x) (q-y) (u+v) l b from original P b a h l eq]
  exact g

theorem placement (m : Cross a h x y u p q v) (w : wins a h (p-x) (q-y) (u+v)) :
    opens (family a h x y u p q v) trial := by
  obtain ⟨l,h,n,b,σ,g⟩ := w
  exact realize m tpos h n g

theorem uniform (m : Cross a h x y u p q v) (w : wins a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) :=
  lower (Oblique14.full m.ph m.pu) tpos (placement m w)

#print axioms permute
#print axioms uniform
end Five.Lift19
