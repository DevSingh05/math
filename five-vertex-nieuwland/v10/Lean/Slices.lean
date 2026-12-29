import Rotor

/-! Two slice evaluations share the same choices of all other
coordinates. Their sum is bounded before maximizing a support value. -/
namespace Five.Rotor
open Box7.Pack Spin8
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000

abbrev Axis := Fin 8

def pin (i : Axis) (v : ℤ) (q : Node) : Node :=
  fun j => if j=i then v else q j

def high (B : Box) (i : Axis) (l u : ℤ) (j : Axis) (a b : ℤ) : ℤ :=
  if j=i then a*l+b*u else max ((a+b)*B.lo j) ((a+b)*B.hi j)

def supp (B : Box) (i : Axis) (l u : ℤ) (f g F G : ℤ) : ℤ :=
  let Y j := high B i l u j f F
  let Z j := high B i l u j g G
  max (max 0 (Y 1)) (max (Y 3+Z 4) (Y 6+Z 7))

def dual (B : Box) (i : Axis) (l u : ℤ) (v w : Rot) (a h : ℤ) : Prop :=
  let b := pin i l (fun _ => a) 0
  let c := pin i u (fun _ => a) 0
  let Y := -v.e*v.q
  let Z := v.e*v.p
  let J := -w.e*w.q
  let K := w.e*w.p
  let n : ℤ := 1000000000000
  100722384 * (supp B i l u (b*Y-h*v.p) (b*Z-h*v.q) (c*J-h*w.p) (c*K-h*w.q) +
    supp B i l u ((n-b)*Y+h*v.p) ((n-b)*Z+h*v.q) ((n-c)*J+h*w.p) ((n-c)*K+h*w.q) +
    n * supp B i l u (-Y) (-Z) (-J) (-K)) ≤ 100000000000000000000*(v.d+w.d)*h

instance (B i l u v w a h) : Decidable (dual B i l u v w a h) := by
  unfold dual;dsimp only;infer_instance

def corners (B : Box) (i : Axis) (l u : ℤ) (v w : Rot) : Prop :=
  dual B i l u v w (B.lo 0) (B.lo 1) ∧ dual B i l u v w (B.lo 0) (B.hi 1) ∧
  dual B i l u v w (B.hi 0) (B.lo 1) ∧ dual B i l u v w (B.hi 0) (B.hi 1)
instance (B i l u v w) : Decidable (corners B i l u v w) := by
  unfold corners;infer_instance

variable {q : Node} {B : Box}

lemma high_bound (h : InBox q B) (i : Axis) (l u : ℤ) (j : Axis) (a b : ℤ) :
    a*pin i l q j+b*pin i u q j ≤ high B i l u j a b := by
  by_cases e : j=i
  · simp [high,pin,e]
  simp only [pin,high,ite_eq_right e,←add_mul]
  exact Spin8.line (h j) _

lemma supp_bound (h : InBox q B) (i : Axis) (l u f g F G : ℤ) (j : Vertex) :
    f*y (pin i l q) j + g*t (pin i l q) j + F*y (pin i u q) j + G*t (pin i u q) j ≤
    supp B i l u f g F G := by
  have Y (j) := high_bound h i l u j f F
  have Z (j) := high_bound h i l u j g G
  unfold supp
  fin_cases j <;> norm_num [y,t]
  · exact Or.inr (Or.inl (Y 1))
  · exact Or.inr (Or.inr (Or.inl (by linarith only [Y 3,Z 4])))
  · exact Or.inr (Or.inr (Or.inr (by linarith only [Y 6,Z 7])))

def both (q : Node) (i : Axis) (l u : ℤ) (v w : Rot)
    (x y z : Vertex) (a h : ℤ) : ℤ :=
  cost v (pin i l q) x y z (pin i l (fun _ => a) 0) h +
  cost w (pin i u q) x y z (pin i u (fun _ => a) 0) h

lemma vertex_pair (h : InBox q B) {i : Axis} {l u a b : ℤ} {v w : Rot}
    (ok : dual B i l u v w a b) (x j k : Vertex) : both q i l u v w x j k a b ≤ 0 := by
  let A := pin i l (fun _ => a) 0
  let C := pin i u (fun _ => a) 0
  let Y₀ := -v.e*v.q
  let Z₀ := v.e*v.p
  let Y₁ := -w.e*w.q
  let Z₁ := w.e*w.p
  let n : ℤ := 1000000000000
  have f := supp_bound h i l u (A*Y₀-b*v.p) (A*Z₀-b*v.q) (C*Y₁-b*w.p) (C*Z₁-b*w.q) x
  have g := supp_bound h i l u ((n-A)*Y₀+b*v.p) ((n-A)*Z₀+b*v.q)
    ((n-C)*Y₁+b*w.p) ((n-C)*Z₁+b*w.q) j
  have m := supp_bound h i l u (-Y₀) (-Z₀) (-Y₁) (-Z₁) k
  dsimp only [A,C,Y₀,Z₀,Y₁,Z₁,n] at f g m
  dsimp only [dual] at ok
  unfold both cost X Y
  linarith only [ok,f,g,m]

lemma through {a b x : ℤ} (p : a ≤ x ∧ x ≤ b) (f : ℤ) (g : ℤ → ℤ)
    (form : ∀ x y, g x - g y = f*(x-y)) (l : g a ≤ 0) (u : g b ≤ 0) :
    g x ≤ 0 := by
  rcases le_total f 0 with d|d
  · have r := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr p.1)
    exact (sub_nonpos.mp ((form x a).trans_le r)).trans l
  have r := mul_nonpos_of_nonneg_of_nonpos d (sub_nonpos.mpr p.2)
  exact (sub_nonpos.mp ((form x b).trans_le r)).trans u

lemma slices (h : InBox q B) {i : Axis} {l u : ℤ} {v w : Rot}
    (m : corners B i l u v w) (x j k : Vertex) :
    both q i l u v w x j k (q 0) (q 1) ≤ 0 := by
  have g (a : ℤ) (L : dual B i l u v w a (B.lo 1)) (H : dual B i l u v w a (B.hi 1)) :
      both q i l u v w x j k a (q 1) ≤ 0 := by
    let f := 100722384*(X v (pin i l q) j-X v (pin i l q) x+
      (X w (pin i u q) j-X w (pin i u q) x))-100000000000000000000*(v.d+w.d)
    refine through (h 1) f (both q i l u v w x j k a) ?_
      (vertex_pair h L x j k) (vertex_pair h H x j k)
    intro s t
    unfold f both cost;ring
  let f := 100722384*(Y v (pin i l q) x - Y v (pin i l q) j +
    (Y w (pin i u q) x - Y w (pin i u q) j))
  refine through (h 0) (if 0=i then 0 else f) (fun a => both q i l u v w x j k a (q 1))
    ?_ (g _ m.1 m.2.1) (g _ m.2.2.1 m.2.2.2)
  intro a b
  by_cases e : 0=i <;> simp only [both,cost,pin,e,f,ite_true,ite_false] <;> ring
#print axioms slices
end Five.Rotor
