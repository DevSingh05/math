import DiamondCheck

/-! Support maxima over Cartesian blocks. The endpoint choice on a host
apex is independent of all choices made in the plug. -/
noncomputable section
namespace Five.Diamond9
open Tetra Box7 Box7.Pack Atlas CornerHull
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
variable {P : Solid} {B : Box} {v : View} {w : ℚ}

private lemma one_dim {x : ℝ} {l h : ℚ} (bounds : (l:ℝ) ≤ x ∧ x ≤ (h:ℝ)) (a : ℚ) :
    (a:ℝ)*x ≤ (max (a*l) (a*h) : ℚ) := by
  rcases le_total (a:ℝ) 0 with t|t
  · exact (mul_le_mul_of_nonpos_left bounds.1 t).trans
      (by rw [←Rat.cast_mul];exact Rat.cast_le.mpr (le_max_left _ _))
  exact (mul_le_mul_of_nonneg_left bounds.2 t).trans
    (by rw [←Rat.cast_mul];exact Rat.cast_le.mpr (le_max_right _ _))

theorem point_bound (m : Enclosed N B P) (f g : ℚ) (i : Vertex) :
    (f:ℝ)*P i 1+(g:ℝ)*P i 2 ≤ linear B f g i := by
  rw [linear,Rat.cast_add]
  exact add_le_add (one_dim (m i 1) f) (one_dim (m i 2) g)

theorem support_bound (m : Enclosed N B P) (f g : ℚ) (i : Vertex) :
    (f:ℝ)*P i 1+(g:ℝ)*P i 2 ≤ support B f g := by
  apply (point_bound m f g i).trans
  apply Rat.cast_le.mpr
  fin_cases i <;> simp [support,le_max_iff]

def ht (B : Box) (v : View) (i : Bool) : ℝ := peak B v i
def lowX (B : Box) (v : View) (i : Bool) : ℝ := lo B (pole v i) 0
def highX (B : Box) (v : View) (i : Bool) : ℝ := hi B (pole v i) 0

def mappedX (v : View) (P : Solid) (i : Vertex) : ℝ :=
  (R:ℝ)*((v.a:ℝ)*P i 1+(v.b:ℝ)*P i 2)
def mappedY (v : View) (P : Solid) (i : Vertex) : ℝ :=
  (R:ℝ)*((-(v.e:ℝ)*v.b)*P i 1+((v.e:ℝ)*v.a)*P i 2)

lemma left_bound (m : Enclosed N B P) (v : View) (l : ℚ) (i : Vertex) :
    (l:ℝ)*mappedY v P i - mappedX v P i ≤ leftCost B v l := by
  have a := support_bound m (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b)) i
  push_cast at a
  unfold mappedX mappedY leftCost
  linarith only [a]

lemma right_bound (m : Enclosed N B P) (v : View) (l : ℚ) (i : Vertex) :
    (l:ℝ)*mappedY v P i + mappedX v P i ≤ rightCost B v l := by
  have a := support_bound m (R*(l*(-v.e*v.b)+v.a)) (R*(l*(v.e*v.a)+v.b)) i
  push_cast at a
  unfold mappedX mappedY rightCost
  linarith only [a]

lemma above_or_lower (m : Enclosed N B P) (a : check B v w) :
    ht B v true < 0 ∨ ∀ i, 0 ≤ mappedY v P i + (w:ℝ) := by
  by_cases no : v.k = 0
  · right
    intro i
    have u := a.2 none
    simp only [row,ite_eq_left no,neg_mul,one_mul] at u
    have z := (Rat.cast_le (K:=ℝ)).mpr u
    have b := support_bound m (-R*(-v.e*v.b)) (-R*(v.e*v.a)) i
    unfold mappedY
    unfold floorCost at z
    push_cast at z b
    linarith only [z,b]
  · exact .inl (Rat.cast_lt_zero.mpr (a.1.2.2.2.2.2 no))

lemma pick_eq (B : Box) (v : View) (e : Pattern) (i : Bool) :
    (pick B v e i : ℝ) = endpoint (lowX B v) (highX B v) (pair v e) i := by
  unfold pick endpoint lowX highX
  split <;> rfl

lemma constraints (m : Enclosed N B P) (a : check B v w) (e : Pattern) :
    constraint (endpoint (lowX B v) (highX B v) (pair v e)) (ht B v)
      (mappedX v P) (fun i => mappedY v P i + (w:ℝ)) := by
  intro i j s t
  have u := a.2 (some (e,i,j))
  simp only [row] at u
  have z := (Rat.cast_le (K:=ℝ)).mpr u
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_sub,Rat.cast_one] at z
  have b := left_bound m v (L B v e i) s
  have c := right_bound m v (U B v e j) t
  have x : (L B v e i:ℝ) = endpoint (lowX B v) (highX B v) (pair v e) i/ht B v i := by
    rw [L,Rat.cast_div,pick_eq,ht]
  have y : (U B v e j:ℝ) = (1-endpoint (lowX B v) (highX B v) (pair v e) j)/ht B v j := by
    rw [U,Rat.cast_div,Rat.cast_sub,Rat.cast_one,pick_eq,ht]
  rw [←x,←y]
  linarith only [z,b,c]

lemma actual (m : Enclosed N B P) (a : check B v w) :
    constraint (fun i => P (pole v i) 0) (ht B v)
      (mappedX v P) (fun i => mappedY v P i + (w:ℝ)) := by
  have b (i : Bool) : lowX B v i ≤ P (pole v i) 0 ∧ P (pole v i) 0 ≤ highX B v i := m _ _
  by_cases h : v.k=0
  · intro i j s t
    let f := (mappedY v P s + (w:ℝ) - (mappedY v P t + w)) / ht B v false
    obtain ⟨e,g⟩ := choose_end (x:=fun i => P (pole v i) 0) b (fun _ => f)
    have c := constraints m a e false false s t
    have d := g false
    simp only [pair,h,ite_true,f,ht,peak,pole,ne_eq,not_true_eq_false,and_false,
      ite_false,endpoint,div_eq_mul_inv] at c d ⊢
    linarith only [c,d]
  · apply extend (L:=lowX B v) (U:=highX B v) b
    intro e
    have q : pair v e = e := by funext i; simp [pair,h]
    rw [←q]
    exact constraints m a e

#print axioms actual
#print axioms constraints
#print axioms above_or_lower
end Five.Diamond9
