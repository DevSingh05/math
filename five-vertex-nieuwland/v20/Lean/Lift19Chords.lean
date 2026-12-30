import Chord19
import Lift19Push
/-! A three-scalar test for all possible host views, when the viewing
direction of the moving copy is prescribed by the pole chord. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Chord19 (On)
open Gram18 (Tri good)
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000
variable {a h x y u p q v s : ℝ} {P : Solid}

theorem replace {A B C : Space} (ha : A∈hull P) (hb : B∈hull P) (hc : C∈hull P)
    (g : good (difference a h (p-x) (q-y) (u+v) (s^2) (trip A B C))) :
    ∃ D E F, On P D ∧ On P E ∧ On P F ∧
      good (difference a h (p-x) (q-y) (u+v) (s^2) (trip D E F)) := by
  obtain ⟨D,hd,w,d⟩ := Chord19.select ha (B-C) (A-C)
  obtain ⟨r,e,z⟩ := first w d
  have u1 := update_good 0 e z g
  obtain ⟨E,he,j,k⟩ := Chord19.select hb (D-C) (B-C)
  obtain ⟨r,e,z⟩ := second j k
  have u2 := update_good 1 e z u1
  obtain ⟨F,hf,m,n⟩ := Chord19.select hc (D-E) (C-E)
  obtain ⟨r,e,z⟩ := third m n
  exact ⟨D,E,F,hd,he,hf,update_good 2 e z u2⟩

def three (a h x y u p q v s : ℝ) :=
  let P := family a h x y u p q v
  ∃ D E F, On P D ∧ On P E ∧ On P F ∧
      good (difference a h (p-x) (q-y) (u+v) (s^2) (trip D E F))

theorem chords (m : Cross a h x y u p q v) (ps : 0<s) :
    opens (family a h x y u p q v) s ↔ three a h x y u p q v s := by
  rw [criterion m ps]
  constructor
  · rintro ⟨W,h,g⟩
    rw [trip_eq] at g
    exact replace (h 0) (h 1) (h 2) g
  rintro ⟨D,E,F,d,e,f,g⟩
  let W : Target := ![D,E,F]
  refine ⟨W,?_,?_⟩
  · intro i;fin_cases i
    · exact Chord19.inside d
    · exact Chord19.inside e
    exact Chord19.inside f
  rw [trip_eq];exact g

theorem no_chords (m : Cross a h x y u p q v) (z : Add18.Region a h x y u p q v) :
    ¬three a h x y u p q v Origin.scale ∧
    1.007224 ≤ number (hull (family a h x y u p q v)) := by
  have pos : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  have e := obstructed m z
  rw [←chords m pos,criterion m pos]
  exact ⟨e.1,e.2.2⟩
#print axioms chords
#print axioms no_chords
end Five.Lift19
