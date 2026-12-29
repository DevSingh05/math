import TiltExamples

/-! To rule out a common tilt for the two face tests, use two
support inequalities on each face. Each face keeps its own vertical
translation. The failure assertion concerns the prescribed support test. -/
namespace Five.Lift10.Blocker
open Box7 Box7.Pack Atlas Diamond9
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

structure Query where
  u : Bool
  v : Bool
  i : Bool
  j : Bool
  m : Vertex
  a : Bool
  n : Vertex
  b : Bool

structure Line where
  w : ℚ
  t : ℚ
  c : ℚ

def pickX (C : Box) (i : Vertex) (h : Bool) :=
  if h then hi C i 0 else lo C i 0

def row (B C : Box) (v : View) (k : Query) : Line :=
  let e : Pattern := fun i => if i then k.v else k.u
  let l := L B v e k.i
  let r := U B v e k.j
  ⟨l+r, R*l*pickX C k.m k.a + R*r*pickX C k.n k.b,
   1-linear C (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b)) k.m
    -linear C (R*(r*(-v.e*v.b)+v.a)) (R*(r*(v.e*v.a)+v.b)) k.n⟩

lemma lower (C : Box) (i : Vertex) (b : Bool) (f g h : ℚ) :
    f * pickX C i b + linear C g h i ≤ sup3 C f g h := by
  have left : f * pickX C i b ≤ max (f * lo C i 0) (f * hi C i 0) := by
    cases b
    · exact le_max_left _ _
    exact le_max_right _ _
  apply (add_le_add left (le_refl (linear C g h i))).trans
  change linear3 C f g h i ≤ _
  fin_cases i <;> simp [sup3,le_max_iff]

lemma constraint {B C : Box} {v : View} {t w : ℚ} (h : test B C v t w) (k : Query) :
    (row B C v k).w * w + (row B C v k).t * t ≤ (row B C v k).c := by
  let e : Pattern := fun i => if i then k.v else k.u
  let l := L B v e k.i
  let r := U B v e k.j
  have a := lower C k.m k.a (R*l*t) (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b))
  have b := lower C k.n k.b (R*r*t) (R*(r*(-v.e*v.b)+v.a)) (R*(r*(v.e*v.a)+v.b))
  have y : (l+r)*w + left3 C v l t + right3 C v r t ≤ 1 := h e k.i k.j
  unfold left3 right3 at y
  change (l+r)*w+(R*l*pickX C k.m k.a+R*r*pickX C k.n k.b)*t ≤
    1-linear C (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b)) k.m
     -linear C (R*(r*(-v.e*v.b)+v.a)) (R*(r*(v.e*v.a)+v.b)) k.n
  linarith only [a,b,y]

def slope (a b : Line) := a.w*b.t-b.w*a.t
def rhs (a b : Line) := a.w*b.c-b.w*a.c

/-- An exact necessary condition, also meaningful for real tilts. -/
def supports (B C : Box) (v : View) (t w : ℝ) :=
  ∀ k : Query, ((row B C v k).w:ℝ)*w+((row B C v k).t:ℝ)*t ≤ ((row B C v k).c:ℝ)
lemma supports_of_test {B C : Box} {v : View} {t w : ℚ} (h : test B C v t w) :
    supports B C v t w := by
  intro k
  exact_mod_cast constraint h k

lemma bound {B C : Box} {v : View} {t w : ℝ} (h : supports B C v t w) (j k : Query)
    (u : 0 < (row B C v j).w) (l : (row B C v k).w < 0) :
    (slope (row B C v j) (row B C v k) : ℝ) * t ≤ (rhs (row B C v j) (row B C v k) : ℝ) := by
  have a := mul_le_mul_of_nonneg_left (h k) (Rat.cast_nonneg (K:=ℝ) |>.mpr u.le)
  have b := mul_le_mul_of_nonpos_left (h j) (Rat.cast_nonpos (K:=ℝ) |>.mpr l.le)
  unfold slope rhs
  push_cast
  linarith only [a,b]

structure Proof where
  i : Fin 8
  flip : Bool
  q0 : Query
  q1 : Query
  q2 : Query
  q3 : Query

def side (B : Box) (i : Fin 8) (s : Bool) := face B i (if s then B.hi i else B.lo i)

def forbids (B : Box) (v : View) (p : Proof) : Prop :=
  let b := side B p.i p.flip
  let d := side B p.i (!p.flip)
  let A := row B b v p.q0
  let C := row B b v p.q1
  let E := row B d v p.q2
  let G := row B d v p.q3
  0<A.w ∧ C.w<0 ∧ 0<E.w ∧ G.w<0 ∧ slope A C < 0 ∧ 0 < slope E G ∧
    rhs A C * slope E G < rhs E G * slope A C

instance (B v p) : Decidable (forbids B v p) := by unfold forbids;dsimp only;infer_instance

theorem real_impossible {B : Box} {v : View} {p : Proof} (c : forbids B v p) :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports B (side B p.i s) v t w := by
  rintro ⟨t,h⟩
  obtain ⟨_,w⟩ := h p.flip
  obtain ⟨_,u⟩ := h (!p.flip)
  let A := row B (side B p.i p.flip) v p.q0
  let C := row B (side B p.i p.flip) v p.q1
  let E := row B (side B p.i (!p.flip)) v p.q2
  let G := row B (side B p.i (!p.flip)) v p.q3
  obtain ⟨a,b,e,g,l,r,f⟩ := c
  have lb : (slope A C:ℝ)*t ≤ (rhs A C:ℝ) := bound w p.q0 p.q1 a b
  have ub : (slope E G:ℝ)*t ≤ (rhs E G:ℝ) := bound u p.q2 p.q3 e g
  have ll : (slope A C:ℝ)<0 := by exact_mod_cast l
  have rr : 0<(slope E G:ℝ) := by exact_mod_cast r
  have ff : (rhs A C:ℝ)*slope E G < (rhs E G:ℝ)*slope A C := by exact_mod_cast f
  exact ff.not_ge (by linarith only [mul_le_mul_of_nonneg_right lb rr.le,
    mul_le_mul_of_nonpos_right ub ll.le])

theorem impossible {B : Box} {v : View} {p : Proof} (c : forbids B v p) :
    ¬ ∃ t : ℚ, ∀ s : Bool, ∃ w : ℚ, test B (side B p.i s) v t w := by
  rintro ⟨t,h⟩
  apply real_impossible c
  refine ⟨t,fun s => ?_⟩
  obtain ⟨w,a⟩ := h s
  exact ⟨w,supports_of_test a⟩
#print axioms real_impossible
#print axioms impossible
end Five.Lift10.Blocker
