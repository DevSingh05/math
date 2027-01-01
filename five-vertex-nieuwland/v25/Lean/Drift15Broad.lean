import Drift15Near
import Drift15Chart
import Drift15Reflect
noncomputable section
namespace Five.Drift15
open Tetra FourVertex Box7
open Ana12 (model)
set_option maxHeartbeats 5500000
set_option maxRecDepth 29000
variable {x y h u v b a c e : ℝ}

/-- A short pole excludes a low value even when the other one is off axis. -/
lemma exclusion (se : e^2=1) (ph : 0<h) (pb : 0<b) (hi : h≤1.11765) (bi : b≤1.11765)
    (pa : 0≤a) (pc : 0≤c) (ra : x^2+y^2=a^2) (rc : u^2+v^2=c^2)
    (sa : a≤0.5) (sc : c≤0.36475)
    (bad : number (hull (model e x y h u v b)) < 1.00722384) :
    1.0595 < h ∧ a < 0.055 := by
  have j : 1.0595*(1+a)<h := by
    by_contra! ng
    have z := Reflect.lower se ph pb.le pa (by linarith) ra pc sc rc.le ng bi
    linarith only [z,bad]
  constructor <;> linarith only [j,pa,hi]

theorem cull (se : e^2=1) (ph : 0<h) (pb : 0<b) (hi : h≤1.11765) (bi : b≤1.11765)
    (pa : 0≤a) (pc : 0≤c) (ra : x^2+y^2=a^2) (rc : u^2+v^2=c^2)
    (sa : a≤0.5) (sc : c≤0.5) (sm : min a c ≤ 0.36475)
    (bad : number (hull (model e x y h u v b)) < 1.00722384) :
    (1.0595 < h ∧ a < 0.055) ∧ (1.0595 < b ∧ c < 0.055) := by
  have z : model (-e) u v b x y h = model e x y h u v b ∘ Equiv.swap (3:Vertex) 4 := by
    funext i
    fin_cases i <;> norm_num [model,Equiv.swap_apply_def]
  have t : number (hull (model (-e) u v b x y h)) < 1.00722384 := by
    rw [z,Meter.reindex];exact bad
  have l := fun r => exclusion se ph pb hi bi pa pc ra rc sa r bad
  have k := fun r => exclusion (by rw [neg_sq,se] : (-e)^2=1) pb ph bi hi pc pa rc ra sc r t
  rcases min_le_iff.mp sm with g|g
  · exact ⟨l (by linarith only [k g]),k g⟩
  exact ⟨l g,k (by linarith only [l g])⟩

def central (a h : ℝ) := a ≤ 0.00009 ∧ 1.11757 ≤ h ∧ h ≤ 1.11765

lemma tiny (pc : 0≤c) (hi : h≤1.11765) (bi : b≤1.11765)
    (g : h+0.9*(c-a) ≤ b) (no : ¬ Room a h) :
    central a h ∧ central c b := by
  unfold Room at no
  push Not at no
  unfold central
  split_ands <;>linarith only [pc,hi,bi,g,no]
#print axioms exclusion
#print axioms cull
end Five.Drift15
