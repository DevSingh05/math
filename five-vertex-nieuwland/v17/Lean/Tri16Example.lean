import Tri16Cell
/-! The exact limit in a midpoint direction on a rational solid. -/
noncomputable section
namespace Five.Tri16.Example
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxRecDepth 34000
set_option maxHeartbeats 5500000

def Q : Solid := ![!₂[0,0,0],!₂[1,0,0],!₂[0.5,0.5,0],!₂[0.5,0,0.5],!₂[0.5,0.5,-0.25]]
def D : Space := !₂[-1,-2,2]
def G : Space := !₂[0.5,0.5,0]
def R : ℝ := √8
def optimum := 3*R/8

theorem direction : D=(2:ℝ) • (Q 0+Q 3-(2:ℝ) • Q 4) := by
  ext i;fin_cases i <;> norm_num [D,Q]

lemma price_bounds (i : Vertex) :
    0≤rowY Q D F 1 i ∧ rowY Q D F 1 i-rowX Q D F (-1) i/3≤8/3 ∧
    rowY Q D F 1 i+rowX Q D F (-1) i/3≤0 := by
  fin_cases i <;> simp only [rowX,rowY,along,size,Shadow9.dot] <;> norm_num [Shadow9.wedge,Q,F,D]

lemma cost_bound (i j k : Vertex) :
    (rowX Q D F (-1) j-rowX Q D F (-1) i)*(1/2) +
    (1/2*rowY Q D F 1 i+(1-1/2)*rowY Q D F 1 j-rowY Q D F 1 k)*3 ≤ 4 := by
  linarith only [(price_bounds i).2.1,(price_bounds j).2.2,(price_bounds k).1]

lemma sizes : size F=1 ∧ cross F G=(1/2)^2 ∧ size D=3^2 ∧ cross D F=R^2 ∧ ⟪F,G⟫=1/2 := by
  unfold cross size R
  simp only [Shadow9.dot,sq_sqrt (by norm_num : (0:ℝ)≤8)]
  norm_num [F,D,G]

lemma rp : 0<R := by unfold R;positivity

lemma fees {s : ℝ} : checks Q F G D F s (-1) 1 ↔
    ∀ i j k, s*((rowX Q D F (-1) j-rowX Q D F (-1) i)*(1/2) +
    (1/2*rowY Q D F 1 i+(1-1/2)*rowY Q D F 1 j-rowY Q D F 1 k)*3) ≤ 1/2*3*R := by
  obtain ⟨u,v,t,p,o⟩ := sizes
  unfold checks
  dsimp only
  simp only [u,v,t,p,o,one_mul,←mul_pow,compare_iff (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<3) (show 0≤1/2*3*R by have := rp;positivity)]
  constructor <;> intro f i j k <;> linarith only [f i j k]

theorem sharp {s : ℝ} (ps : 0<s) : checks Q F G D F s (-1) 1 ↔ s≤optimum := by
  rw [fees]
  constructor
  · intro ok
    have g := ok 1 0 0
    simp only [rowX,rowY,along,size,Shadow9.dot] at g
    norm_num [Shadow9.wedge,Q,D,F] at g
    unfold optimum;linarith only [g]
  intro z i j k
  unfold optimum at z
  linarith only [z,mul_le_mul_of_nonneg_left (cost_bound i j k) ps.le]

theorem gain : 1.06 < optimum ∧ optimum ≤ number (hull Q) := by
  have g : 1.06 < optimum := by
    have b : R^2=8 := sq_sqrt (by norm_num)
    unfold optimum;nlinarith only [b,rp]
  have s : 0<optimum := by linarith only [g]
  let σ := Equiv.swap (3:Vertex) 4
  have e : Q=family 0.5 0.5 0.5 0.5 0.25 0.5 0 0.5 ∘ σ := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [Q,family,σ,Equiv.swap_apply_def]
  have f : Meter.Full Q := by
    rw [e,Meter.Full,Meter.reindex];exact Oblique14.full (by norm_num) (by norm_num)
  refine ⟨g,Five.lower f s (project (i:=0) (j:=1) (k:=2) (d:=D) (e:=F) (f:=-1) (g:=1) ?_)⟩
  have l : Q 1-Q 0=F := by ext i;fin_cases i <;> norm_num [Q,F]
  have b : Q 2-Q 0=G := by ext i;fin_cases i <;> norm_num [Q,G]
  obtain ⟨u,v,t,p,_⟩ := sizes
  refine ⟨by norm_num,by norm_num,?_,?_,?_,?_,?_⟩
  · rw [l,u];norm_num
  · rw [l,b,v];norm_num
  · rw [t];norm_num
  · rw [p];exact sq_pos_of_pos rp
  rw [l,b];exact (sharp s).mpr le_rfl
#print axioms sharp
#print axioms gain
end Five.Tri16.Example
