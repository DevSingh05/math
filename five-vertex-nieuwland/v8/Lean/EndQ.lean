import EndView
import Domain8Q
import TriangleQ
namespace Five.EndView
open Tetra Box7.Pack Cells
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

structure Spin where
  p : ℚ
  q : ℚ
  e : ℚ

def spin (t e : ℚ) : Spin := ⟨(1-t^2)/(1+t^2),2*t/(1+t^2),e⟩

def cost (n : ℕ) (x : Node) (r : ℚ) (w : Spin) : ℚ :=
  let a := (x 0:ℚ)/n
  let h := (x 1:ℚ)/n
  let P := Box7.gridQ n x
  let X := fun i => w.p*P i 1+w.q*P i 2
  let Z := fun i => w.e*(w.p*P i 2-w.q*P i 1)
  r * (-Support8.floor5 (fun i => h*X i-a*Z i) -
       Support8.floor5 (fun i => -h*X i-(1-a)*Z i) -
       Support8.floor5 Z)

def ok (n : ℕ) (x : Node) (r : ℚ) (w : Spin) : Prop :=
  w.p^2+w.q^2=1 ∧ w.e^2=1 ∧ 0 < (x 1:ℚ)/n ∧ 0 ≤ r ∧ cost n x r w ≤ (x 1:ℚ)/n
instance (n x r w) : Decidable (ok n x r w) := by unfold ok;infer_instance

theorem sound {n : ℕ} {x : Node} {r : ℚ} {w : Spin} (u : ok n x r w) :
    Witness (geom (grid n x)) (r:ℝ) := by
  obtain ⟨d,e,p,pr,l⟩ := u
  have ph : 0 < grid n x 1 := by
    have h := (Rat.cast_pos (K:=ℝ)).mpr p
    push_cast at h; exact h
  refine fit (p:=w.p) (q:=w.q) (e:=w.e) (by exact_mod_cast d)
    (by exact_mod_cast e) ph ?_
  intro i j k
  let a := (x 0:ℚ)/n
  let h := (x 1:ℚ)/n
  let P := Box7.gridQ n x
  let X := fun i => w.p*P i 1+w.q*P i 2
  let Z := fun i => w.e*(w.p*P i 2-w.q*P i 1)
  have b : r*(h*(X j-X i)+a*Z i+(1-a)*Z j-Z k) ≤ h := by
    apply le_trans _ l
    apply mul_le_mul_of_nonneg_left _ pr
    change _ ≤ -Support8.floor5 (fun i => h*X i-a*Z i) -
       Support8.floor5 (fun i => -h*X i-(1-a)*Z i) - Support8.floor5 Z
    linarith only [Support8.floor5_le (fun i => h*X i-a*Z i) i,
      Support8.floor5_le (fun i => -h*X i-(1-a)*Z i) j,Support8.floor5_le Z k]
  have f (i j) : (P i j:ℝ) = ix (grid n x) j i := by
    fin_cases i <;> fin_cases j <;> simp [P,Box7.gridQ,ix,data,grid]
  have t := (Rat.cast_le (K:=ℝ)).mpr b
  unfold X Z a h at t
  push_cast at t
  simp only [f] at t
  exact t
#print axioms sound
end Five.EndView
