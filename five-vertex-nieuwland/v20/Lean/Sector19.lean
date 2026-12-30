import Sector19Plain
import Sector19Family
/-! A continuous sector independent of both the segment crossing and
height split. Even the equilateral case admits a strict 1.1 comparison
for these lateral displacements and a full range of heights. -/
noncomputable section
namespace Five.Sector19
open Tetra FourVertex Real
open Chord15 (Cross)
open Oblique14 (family)
open Grid16 (length2 trial)
set_option maxHeartbeats 4400000
set_option maxRecDepth 32000
variable {a h x y u p q v d e t : ℝ}

def wins (a h d e t : ℝ) := ∃ R : Rule, verified R ∧ region R a h d e t

theorem uniform (m : Cross a h x y u p q v) (g : wins a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) := by
  obtain ⟨R,r,f⟩ := g
  exact trial_bound m r f

theorem triple (m : Cross a h x y u p q v) (l : 0.4≤a) (r : a≤0.5)
    (z : 0.75≤a^2+h^2) (d : p-x=3*a) (e : q-y=3*h) (t : u+v≤2.5) :
    1.1 < number (hull (family a h x y u p q v)) := by
  have b : region long a h (p-x) (q-y) (u+v) := by
    have f := pow_le_pow_left₀ (add_pos m.pu m.pv).le t 2
    rw [d,e]
    norm_num [region,Domain,long,abs_le,length2]
    split_ands <;> linarith only [l,r,z,m.l,f,sq_nonneg (u+v)]
  have g := lower m c6 b
  norm_num [long] at g
  norm_num;exact g

theorem contrast (m : Cross (1/2) h x y u p q v) (eq : h^2=3/4)
    (d : p-x=3/2) (e : q-y=3*h) (t : u+v≤2.5) :
    1.1 < number (hull (family (1/2) h x y u p q v)) ∧
    ∀ s : ℝ, 1≤s → ∀ b σ, ¬Lift19.reaches (1/2) h (p-x) (q-y) (u+v) s 0 b σ := by
  refine ⟨triple m (by norm_num) (by norm_num) (by linarith only [eq]) (by linarith only [d]) e t,
    fun s ps => plain eq ps⟩
#print axioms uniform
#print axioms triple
#print axioms contrast
end Five.Sector19
