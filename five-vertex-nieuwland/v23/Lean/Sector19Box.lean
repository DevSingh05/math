import Sector19Form
/-! An interval in each of the five transformed coordinates reduces to
32 rational tests, regardless of the location of the crossing point. -/
noncomputable section
namespace Five.Sector19
open Tetra FourVertex Gram18
open Grid16 (length2)
set_option maxHeartbeats 7800000
set_option maxRecDepth 37000

structure Rule where
  a0 : ℚ
  m0 : ℚ
  r : ℚ
  u : ℚ
  v : ℚ
  z : ℚ
  f : ℚ
  l : ℚ
  A : ℚ
  B : ℚ
  s : ℚ

def corner (R : Rule) (a m x y z : ℚ) : Prop :=
  let d := R.r*a+x
  let g := R.r*m+y
  let S := R.r^2*m+z
  let w := 1-R.l
  let k := R.s^2
  let J := w^2*m+2*R.l*w*g+R.l^2*S-k+k*(2*d*R.A-S*R.A^2)
  let L := w^2-k*m+k*(2*g*R.B-S*R.B^2)
  let Z := w^2*a+R.l*w*d-k*a+k*(d*R.B+g*R.A-S*R.A*R.B)
  0<J ∧ Z^2<J*L
instance (R : Rule) (a m x y z : ℚ) : Decidable (corner R a m x y z) := by
  unfold corner;infer_instance

def pick (l r : ℚ) (b : Bool) := if b then r else l
def certified (R : Rule) :=
  ∀ i j k n o : Bool, corner R (pick R.a0 (1/2) i) (pick R.m0 1 j)
    (pick (-R.u) R.u k) (pick (-R.v) R.v n) (pick R.z R.f o)
instance (R : Rule) : Decidable (certified R) := by unfold certified;infer_instance

def Domain (R : Rule) (a m d g S : ℝ) :=
  (R.a0 ≤ a ∧ a≤1/2) ∧ (R.m0 ≤ m ∧ m≤1) ∧
  |d-R.r*a| ≤ R.u ∧ |g-R.r*m| ≤ R.v ∧ (R.z ≤ S-R.r^2*m ∧ S-R.r^2*m ≤ R.f)

def cost (R : Rule) (x y a m D G Z : ℝ) :=
  Q a m (R.r*a+D) (R.r*m+G) (R.r^2*m+Z) R.l ((R.s:ℝ)^2) R.A R.B x y

lemma positive_corner {R : Rule} {a m d g z : ℚ} (h : corner R a m d g z)
    (x y : ℝ) (ne : x≠0 ∨ y≠0) : 0<cost R x y a m d g z := by
  let D : ℝ := R.r*(a:ℝ)+d
  let G : ℝ := R.r*(m:ℝ)+g
  let S : ℝ := (R.r:ℝ)^2*m+z
  let w : ℝ := 1-R.l
  let k := (R.s:ℝ)^2
  let J := w^2*m+2*R.l*w*G+(R.l:ℝ)^2*S-k+k*(2*D*R.A-S*(R.A:ℝ)^2)
  let L := w^2-k*m+k*(2*G*R.B-S*(R.B:ℝ)^2)
  let Z := w^2*a+R.l*w*D-k*a+k*(D*R.B+G*R.A-S*R.A*R.B)
  have q : 0<J ∧ Z^2<J*L := by
    unfold J Z L D G S k w
    exact_mod_cast h
  have e : cost R x y a m d g z = J*x^2+2*Z*x*y+L*y^2 := rfl
  rw [e]
  by_cases u : y=0
  · rw [u];simp only [mul_zero,add_zero,sq]
    simpa only [sq] using mul_pos q.1 (sq_pos_of_ne_zero (ne.resolve_right (not_not.mpr u)))
  apply pos_of_mul_pos_right _ q.1.le
  linarith only [mul_lt_mul_of_pos_right q.2 (sq_pos_of_ne_zero u),sq_nonneg (J*x+Z*y)]

lemma segment {l h : ℚ} {v : ℝ} (m : (l:ℝ)≤v ∧ v≤h) (U : ℝ → ℝ)
    (f : ((h:ℝ)-l)*U v = ((h:ℝ)-v)*U l+(v-l)*U h)
    (k : ∀ b : Bool, 0<U (pick l h b)) : 0<U v := by
  have a : 0<U l := k false
  have b : 0<U h := k true
  rcases eq_or_lt_of_le m.1 with r|r
  · exact r ▸ a
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (m.1.trans m.2))
  rw [f]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr m.2) a.le)
    (mul_pos (sub_pos.mpr r) b)

theorem interpolate {R : Rule} {a m d g S : ℝ}
    (h : certified R) (q : Domain R a m d g S) : test a m d g S R.l ((R.s:ℝ)^2) R.A R.B := by
  intro x y ne
  have t : 0<cost R x y a m (d-R.r*a) (g-R.r*m) (S-R.r^2*m) := by
    have a0 : (R.a0:ℝ)≤a ∧ a≤((1/2:ℚ):ℝ) := by norm_num;exact q.1
    have m0 : (R.m0:ℝ)≤m ∧ m≤((1:ℚ):ℝ) := by norm_num;exact q.2.1
    have d0 : ((-R.u:ℚ):ℝ)≤d-R.r*a ∧ d-R.r*a≤R.u := by
      rw [Rat.cast_neg];exact abs_le.mp q.2.2.1
    have g0 : ((-R.v:ℚ):ℝ)≤g-R.r*m ∧ g-R.r*m≤R.v := by
      rw [Rat.cast_neg];exact abs_le.mp q.2.2.2.1
    refine segment a0 (fun t => cost R x y t m (d-R.r*a) (g-R.r*m) (S-R.r^2*m)) ?_ ?_
    · unfold cost Q;ring
    intro i
    refine segment m0 (fun t => cost R x y (pick R.a0 (1/2) i) t (d-R.r*a) (g-R.r*m) (S-R.r^2*m)) ?_ ?_
    · unfold cost Q;ring
    intro j
    refine segment d0 (fun t => cost R x y (pick R.a0 (1/2) i) (pick R.m0 1 j) t (g-R.r*m) (S-R.r^2*m)) ?_ ?_
    · unfold cost Q;ring
    intro k
    refine segment g0 (fun t => cost R x y (pick R.a0 (1/2) i) (pick R.m0 1 j) (pick (-R.u) R.u k) t (S-R.r^2*m)) ?_ ?_
    · unfold cost Q;ring
    intro n
    refine segment q.2.2.2.2 (fun t => cost R x y (pick R.a0 (1/2) i) (pick R.m0 1 j) (pick (-R.u) R.u k) (pick (-R.v) R.v n) t) ?_ ?_
    · unfold cost Q;ring
    intro p
    exact positive_corner (h i j k n p) x y ne
  unfold cost at t
  simpa only [add_sub_cancel] using t
#print axioms interpolate
end Five.Sector19
