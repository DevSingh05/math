import DiamondBounds

/-! A successful rational two-apex test gives a real projection witness
at every point of the entire box, including all faces and edges. -/
noncomputable section
namespace Five.Diamond9
open Tetra FourVertex Tetra.Expansion Box7 Box7.Pack Atlas CornerHull
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {P : Solid} {B : Box} {v : View} {w : ℚ}

def axis : Space := !₂[1,0,0]
def tilt (v : View) : Space := !₂[0,(v.p:ℝ),v.q]
def first (v : View) : Space := !₂[0,(v.a:ℝ),v.b]
def second (v : View) : Space := !₂[0,-(v.e:ℝ)*v.b,(v.e:ℝ)*v.a]

lemma host_ortho (a : valid B v) : Ortho2 axis (tilt v) := by
  have e : (v.p:ℝ)^2+(v.q:ℝ)^2 = 1 := by exact_mod_cast a.1
  simp only [axis,tilt,Ortho2,Five.triple]
  exact ⟨by norm_num,by linarith only [e],by ring⟩

lemma plug_ortho (a : valid B v) : Ortho2 (first v) (second v) := by
  have e : (v.a:ℝ)^2+(v.b:ℝ)^2 = 1 := by exact_mod_cast a.2.1
  have s : (v.e:ℝ)^2=1 := by exact_mod_cast a.2.2.1
  simp only [first,second,Ortho2,Five.triple]
  refine ⟨by linarith only [e],?_,by ring⟩
  linarith only [e,congrArg (fun t => t*((v.a:ℝ)^2+(v.b:ℝ)^2)) s]

private lemma expand (x : Space) : x = !₂[x 0,x 1,x 2] := by
  ext j;fin_cases j <;> rfl

lemma host_point (v : View) (P : Solid) (i : Vertex) :
    (P i 0,(v.p:ℝ)*P i 1+(v.q:ℝ)*P i 2) ∈ panel P axis (tilt v) := by
  have e : shot axis (tilt v) (P i) =
      (P i 0,(v.p:ℝ)*P i 1+(v.q:ℝ)*P i 2) := by
    conv_lhs => rw [expand (P i)]
    simp [shot,axis,tilt,Five.triple]
  rw [←e]
  exact Five.corner i

lemma base_points (m : Enclosed N B P) (v : View) :
    ((0,0):Plane) ∈ panel P axis (tilt v) ∧
    ((1,0):Plane) ∈ panel P axis (tilt v) := by
  have o (i : Fin 3) : P 0 i = 0 := by
    have z := m 0 i
    fin_cases i <;> norm_num [gridQ,Cells.data] at z ⊢ <;> linarith only [z]
  have e (i : Fin 3) : P 1 i = (![1,0,0] : Fin 3 → ℝ) i := by
    have z := m 1 i
    fin_cases i <;> norm_num [gridQ,Cells.data] at z ⊢ <;> linarith only [z]
  constructor
  · simpa [o] using host_point v P 0
  · simpa [e] using host_point v P 1

lemma apices (m : Enclosed N B P) (a : valid B v) (i : Bool) :
    (P (pole v i) 0,ht B v i) ∈ panel P axis (tilt v) := by
  obtain ⟨o,u⟩ := base_points m v
  have t := a.2.2.2.1 i
  have y : 0 ≤ P (pole v i) 0 ∧ P (pole v i) 0 ≤ 1 :=
    ⟨(Rat.cast_nonneg.mpr t.1).trans (m _ _).1,(m _ _).2.trans (by rw [←Rat.cast_one (α:=ℝ)]; exact Rat.cast_le.mpr t.2)⟩
  apply reduce (convex_convexHull ℝ _) o u (host_point v P (pole v i)) y
  by_cases p : i = true ∧ v.k ≠ 0
  · right
    refine ⟨?_,?_⟩
    · rw [p.1,ht]
      exact Rat.cast_lt_zero.mpr (a.2.2.2.2.2 p.2)
    · rw [pole,ite_eq_left p,ht,peak,ite_eq_left p]
      exact point_bound m v.p v.q v.k
  · left
    constructor
    · have e := a.2.2.2.2.1
      simp only [peak,Bool.false_eq_true,false_and,ite_false] at e
      rw [ht,peak,ite_eq_right p]
      exact Rat.cast_pos.mpr e
    · rw [pole,ite_eq_right p,ht,peak,ite_eq_right p,Rat.cast_neg]
      have u := point_bound m (-v.p) (-v.q) 2
      rw [Rat.cast_neg,Rat.cast_neg] at u
      linarith only [u]

theorem real_checked (m : Enclosed N B P) (a : check B v w) :
    Witness P (R:ℝ) := by
  obtain ⟨o,u⟩ := base_points m v
  apply geometry (L:=fun i => P (pole v i) 0) (U:=fun i => P (pole v i) 0) (w:=(w:ℝ)) (host_ortho a.1) (plug_ortho a.1) o u (apices m a.1)
    (Rat.cast_pos.mpr a.1.2.2.2.2.1) (above_or_lower m a) _ _ (by
      intro e; have z : endpoint (fun i => P (pole v i) 0) (fun i => P (pole v i) 0) e = (fun i => P (pole v i) 0) := by funext i; simp [endpoint]
      rw [z]; exact actual m a)
  · exact fun i => ⟨le_rfl,le_rfl⟩
  · intro i
    have k : shot (first v) (second v) (P i) =
        ((v.a:ℝ)*P i 1+(v.b:ℝ)*P i 2,
          (-(v.e:ℝ)*v.b)*P i 1+((v.e:ℝ)*v.a)*P i 2) := by
      conv_lhs => rw [expand (P i)]
      simp [shot,first,second,Five.triple]
    rw [k]
    exact ⟨rfl,rfl⟩

theorem real_sound (m : Enclosed N B P) (a : ok B v) : Witness P (R:ℝ) := by
  obtain ⟨_,k⟩ := check_iff.mp a
  exact real_checked m k

theorem enclosed_grid {z : Node} (h : InBox z B) :
    Enclosed N B (Cells.geom (Cells.grid N z)) := by
  intro i k
  rw [← gridQ_cast]
  have e : embed (gridQ N z i) k = (gridQ N z i k : ℝ) := by fin_cases k <;> rfl
  rw [e]
  obtain ⟨a,b⟩ := point_has N h i k
  exact ⟨Rat.cast_le.mpr a,Rat.cast_le.mpr b⟩

theorem grid_fit {z : Node} (h : InBox z B) (a : ok B v) :
    Witness (Cells.geom (Cells.grid N z)) (R:ℝ) :=
  real_sound (enclosed_grid h) a

theorem sound {z : Node} {x : Cells.E} (h : InBox z B) (a : ok B v)
    (c : Core x) (d : Atlas.close x z) :
    Origin.scale < number (hull (Cells.geom x)) :=
  discard c d (grid_fit h a)

#print axioms real_checked
#print axioms real_sound
#print axioms grid_fit
#print axioms sound
end Five.Diamond9
