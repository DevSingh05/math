import EndQ
/-! Certifying a complete integer block with a single direction.
The proof treats the height in the plug independently of the height
in the opening. The three support values may use different corners. -/
namespace Five.Spin8
open Box7 Box7.Pack Cells Atlas
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

structure Rot where
  p : ℤ
  q : ℤ
  d : ℤ
  e : ℤ

def rect (B : Box) (f g : ℤ) (i j : Fin 8) : ℤ :=
  max (f*B.lo i) (f*B.hi i) + max (g*B.lo j) (g*B.hi j)
def support (B : Box) (f g : ℤ) : ℤ :=
  max (max 0 (f*B.hi 1)) (max (rect B f g 3 4) (rect B f g 6 7))

def bill (B : Box) (v : Rot) (a h : ℤ) :=
  let u := -v.e*v.q
  let w := v.e*v.p
  100722384 * (support B (a*u-h*v.p) (a*w-h*v.q) +
    support B ((1000000000000-a)*u+h*v.p) ((1000000000000-a)*w+h*v.q) +
    1000000000000 * support B (-u) (-w)) ≤ 100000000000000000000*v.d*h

def ok (B : Box) (v : Rot) : Prop :=
  0 < B.lo 1 ∧ 0 < v.d ∧ v.p^2+v.q^2=v.d^2 ∧ v.e^2=1 ∧
  bill B v (B.lo 0) (B.lo 1) ∧ bill B v (B.lo 0) (B.hi 1) ∧
  bill B v (B.hi 0) (B.lo 1) ∧ bill B v (B.hi 0) (B.hi 1)

instance (B v a h) : Decidable (bill B v a h) := by unfold bill;dsimp only;infer_instance
instance (B v) : Decidable (ok B v) := by unfold ok;infer_instance

def y (z : Node) : Vertex → ℤ := ![0,0,z 1,z 3,z 6]
def t (z : Node) : Vertex → ℤ := ![0,0,0,z 4,z 7]
def X (v : Rot) (z : Node) (i : Vertex) := v.p*y z i+v.q*t z i
def Y (v : Rot) (z : Node) (i : Vertex) := (-v.e*v.q)*y z i+v.e*v.p*t z i

lemma line {L U z : ℤ} (k : L ≤ z ∧ z ≤ U) (p : ℤ) :
    p*z ≤ max (p*L) (p*U) := by
  rcases le_total p 0 with a|a
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left k.1 a)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left k.2 a)

lemma bound {B : Box} {z : Node} (h : InBox z B) (l : 0 < B.lo 1)
    (f g : ℤ) (i : Vertex) : f*y z i + g*t z i ≤ support B f g := by
  have mid : f*z 1 ≤ max 0 (f*B.hi 1) := by
    have h := line (L:=0) ⟨l.le.trans (h 1).1,(h 1).2⟩ f
    simpa only [mul_zero] using h
  have r (i j) : f*z i + g*z j ≤ rect B f g i j := add_le_add (line (h i) f) (line (h j) g)
  fin_cases i <;> norm_num [y,t]
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left mid
  · exact le_max_of_le_right (le_max_of_le_left (r 3 4))
  · exact le_max_of_le_right (le_max_of_le_right (r 6 7))

def cost (v : Rot) (z : Node) (i j k : Vertex) (a h : ℤ) :=
  100722384 * (h*(X v z j-X v z i)+a*Y v z i+
    (1000000000000-a)*Y v z j - 1000000000000*Y v z k) - 100000000000000000000*v.d*h

lemma corner {B : Box} {z : Node} {v : Rot} (r : InBox z B) (l : 0 < B.lo 1)
    (i j k : Vertex) (a h : ℤ) (b : bill B v a h) : cost v z i j k a h ≤ 0 := by
  let u := -v.e*v.q
  let w := v.e*v.p
  have s := bound r l (a*u-h*v.p) (a*w-h*v.q) i
  have f := bound r l ((1000000000000-a)*u+h*v.p) ((1000000000000-a)*w+h*v.q) j
  have m := bound r l (-u) (-w) k
  dsimp only [bill] at b
  unfold cost X Y
  dsimp only [u,w] at s f m
  linarith only [b,s,f,m]

lemma all {B : Box} {z : Node} {v : Rot} (r : InBox z B) (w : ok B v)
    (i j k : Vertex) : cost v z i j k (z 0) (z 1) ≤ 0 := by
  obtain ⟨l,_,_,_,p,q,s,t⟩ := w
  have inter (a : ℤ) (u : bill B v a (B.lo 1)) (e : bill B v a (B.hi 1)) :
      cost v z i j k a (z 1) ≤ 0 := by
    have g := corner r l i j k _ _ u
    have m := corner r l i j k _ _ e
    let f := 100722384 * (X v z j - X v z i) - 100000000000000000000*v.d
    have d := line (r 1) f
    rcases max_choice (f*B.lo 1) (f*B.hi 1) with b|b <;> rw [b] at d <;>
      unfold f at d <;> unfold cost at * <;> linarith only [d,g,m]
  have g := inter _ p q
  have m := inter _ s t
  let f := 100722384 * (Y v z i - Y v z j)
  have d := line (r 0) f
  rcases max_choice (f*B.lo 0) (f*B.hi 0) with b|b <;> rw [b] at d <;>
    unfold f at d <;> unfold cost at * <;> linarith only [d,g,m]

theorem grid_fit {B : Box} {z : Node} {v : Rot} (r : InBox z B) (w : ok B v) :
    Witness (geom (grid N z)) (R:ℝ) := by
  have dp : 0 < (v.d:ℝ) := by exact_mod_cast w.2.1
  have unit : (v.p/(v.d:ℝ))^2 + (v.q/(v.d:ℝ))^2 = 1 := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul]
    exact_mod_cast w.2.2.1
  have sign : (v.e:ℝ)^2 = 1 := by exact_mod_cast w.2.2.2.1
  have ph : 0 < grid N z 1 := by
    have a := w.1.trans_le (r 1).1
    exact div_pos (by exact_mod_cast a) (by norm_num [N])
  apply EndView.fit unit sign ph
  intro i j k
  have yz (m : Vertex) : ix (grid N z) 1 m = (y z m:ℝ)/1000000000000 ∧
      ix (grid N z) 2 m = (t z m:ℝ)/1000000000000 := by
    fin_cases m <;> norm_num [y,t,ix,grid,data,N]
  have g := (Int.cast_le (R:=ℝ)).mpr (all r w i j k)
  unfold cost X Y at g
  push_cast at g
  simp only [EndView.fee,EndView.turnX,EndView.turnY,(yz i).1,(yz i).2,
    (yz j).1,(yz j).2,(yz k).1,(yz k).2]
  norm_num [grid,N,R]
  field_simp
  linarith only [g]

theorem sound {B : Box} {z : Node} {v : Rot} {x : Cells.E}
    (r : InBox z B) (w : ok B v) (c : Atlas.Core x) (d : Atlas.close x z) :
    Origin.scale < FourVertex.number (hull (geom x)) :=
  discard c d (grid_fit r w)

#print axioms grid_fit
#print axioms sound
end Five.Spin8
