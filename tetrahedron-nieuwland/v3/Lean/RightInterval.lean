import SharpRightDefs

/-! Fixed-point intervals for a short secant computation. All endpoints
are integers in units of 10⁻⁸. Square roots are checked by squaring. -/

noncomputable section
namespace SharpRight.Secant
open Real
set_option maxHeartbeats 1600000

def D : ℤ := 100000000
def val (a : ℤ) : ℝ := a / (D : ℝ)

theorem dpos : (0:ℝ) < (D : ℝ) := by norm_num [D]
theorem mono {a b : ℤ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) dpos.le

structure I where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace I
def mem (u : I) (x : ℝ) : Prop := val u.a ≤ x ∧ x ≤ val u.b

def point (n : ℤ) : I := ⟨n,n⟩
def plus (u v : I) : I := ⟨u.a+v.a,u.b+v.b⟩
def neg (u : I) : I := ⟨-u.b,-u.a⟩
def times (u v : I) : I :=
  ⟨min (min (u.a*v.a) (u.a*v.b)) (min (u.b*v.a) (u.b*v.b)) / D,
    -( -max (max (u.a*v.a) (u.a*v.b)) (max (u.b*v.a) (u.b*v.b)) / D)⟩
def inv (u : I) : I := ⟨(D*D)/u.b,-(-(D*D)/u.a)⟩

def fitsRoot (u v : I) : Prop :=
  0 < v.a ∧ v.a*v.a ≤ u.a*D ∧ u.b*D ≤ v.b*v.b ∧ 0 < v.b
instance (u v : I) : Decidable (fitsRoot u v) := by unfold fitsRoot; infer_instance

variable {x y : ℝ} {u v : I}

theorem pos (h : u.mem x) (p : 0 < u.a) : 0 < x := by
  refine lt_of_lt_of_le ?_ h.1
  exact div_pos (by exact_mod_cast p) dpos

theorem zero : (point 0).mem 0 := by norm_num [point,mem,val]
theorem one : (point D).mem 1 := by norm_num [point,mem,val,D]

theorem add (h : u.mem x) (k : v.mem y) : (plus u v).mem (x+y) := by
  simp only [mem,val,plus,Int.cast_add,add_div]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem minus (h : u.mem x) : u.neg.mem (-x) := by
  simp only [mem,val,neg,Int.cast_neg,neg_div]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

private theorem rnd (a b : ℤ) (h : 0 < b) :
    ((a/b:ℤ) : ℝ)*(b:ℝ) ≤ (a:ℝ) ∧
    (a:ℝ) ≤ ((-(-a/b):ℤ) : ℝ)*(b:ℝ) := by
  constructor
  · exact_mod_cast Int.ediv_mul_le a h.ne'
  · have t := Int.ediv_mul_le (-a) h.ne'
    have j : a ≤ -(-a/b)*b := by rw [neg_mul]; exact neg_le_neg_iff.mp (by simpa using t)
    exact_mod_cast j

private theorem low {a b c : ℤ} (h : a ≤ b*c) : val (a/D) ≤ val b * val c := by
  have l := (rnd a D (by decide)).1
  have q : (a:ℝ) ≤ (b:ℝ)*c := by exact_mod_cast h
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ dpos (mul_pos dpos dpos)).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (l.trans q) dpos.le

private theorem high {a b c : ℤ} (h : b*c ≤ a) : val b * val c ≤ val (-(-a/D)) := by
  have l := (rnd a D (by decide)).2
  have q : (b:ℝ)*c ≤ (a:ℝ) := by exact_mod_cast h
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos dpos dpos) dpos).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (q.trans l) dpos.le

private theorem between {l r z b c : ℝ} (h : b ≤ z ∧ z ≤ c) (y : ℝ)
    (p : l ≤ b*y ∧ b*y ≤ r) (q : l ≤ c*y ∧ c*y ≤ r) : l ≤ z*y ∧ z*y ≤ r := by
  rcases le_total 0 y with hy|hy
  · exact ⟨p.1.trans (mul_le_mul_of_nonneg_right h.1 hy),
      (mul_le_mul_of_nonneg_right h.2 hy).trans q.2⟩
  · exact ⟨q.1.trans (mul_le_mul_of_nonpos_right h.2 hy),
      (mul_le_mul_of_nonpos_right h.1 hy).trans p.2⟩

theorem mul (h : u.mem x) (k : v.mem y) : (times u v).mem (x*y) := by
  unfold mem times
  apply between h
  · rw [mul_comm (val u.a) y]
    apply between k
    · rw [mul_comm (val v.a)]
      exact ⟨low (min_le_of_left_le (min_le_left _ _)),high (le_max_of_le_left (le_max_left _ _))⟩
    · rw [mul_comm (val v.b)]
      exact ⟨low (min_le_of_left_le (min_le_right _ _)),high (le_max_of_le_left (le_max_right _ _))⟩
  · rw [mul_comm (val u.b) y]
    apply between k
    · rw [mul_comm (val v.a)]
      exact ⟨low (min_le_of_right_le (min_le_left _ _)),high (le_max_of_le_right (le_max_left _ _))⟩
    · rw [mul_comm (val v.b)]
      exact ⟨low (min_le_of_right_le (min_le_right _ _)),high (le_max_of_le_right (le_max_right _ _))⟩

theorem recip (h : u.mem x) (p : 0 < u.a) : u.inv.mem (x⁻¹) := by
  have px := pos h p
  have pb : 0 < (u.b:ℝ) := by
    have l := px.trans_le h.2
    exact (div_pos_iff_of_pos_right dpos).mp l
  have pa : 0 < (u.a:ℝ) := by exact_mod_cast p
  have e := (rnd (D*D) u.b (by exact_mod_cast pb)).1
  have f := (rnd (D*D) u.a p).2
  rw [Int.cast_mul D D] at e f
  constructor
  · refine le_trans ?_ (one_div_le_one_div_of_le px h.2 |>.trans_eq (one_div x))
    simp only [inv,val,one_div,inv_div]
    exact (div_le_div_iff₀ dpos pb).mpr e
  · refine le_trans ((one_div x).symm.le.trans (one_div_le_one_div_of_le (div_pos pa dpos) h.1)) ?_
    simp only [inv,val,one_div,inv_div]
    exact (div_le_div_iff₀ pa dpos).mpr f

theorem sqrt (h : u.mem x) (p : u.fitsRoot v) : v.mem (√x) := by
  obtain ⟨a,b,c,d⟩ := p
  have a' : 0 < val v.a := div_pos (by exact_mod_cast a) dpos
  have d' : 0 < val v.b := div_pos (by exact_mod_cast d) dpos
  have b' : (val v.a)^2 ≤ val u.a := by
    have t : (v.a:ℝ)*v.a ≤ (u.a:ℝ)*D := by exact_mod_cast b
    unfold val
    rw [div_pow,sq,sq]
    exact (div_le_div_iff₀ (mul_pos dpos dpos) dpos).mpr (by rw [← mul_assoc (u.a:ℝ)]; exact mul_le_mul_of_nonneg_right t dpos.le)
  have c' : val u.b ≤ (val v.b)^2 := by
    have t : (u.b:ℝ)*D ≤ (v.b:ℝ)*v.b := by exact_mod_cast c
    unfold val
    rw [div_pow,sq,sq]
    exact (div_le_div_iff₀ dpos (mul_pos dpos dpos)).mpr (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right t dpos.le)
  have low' := b'.trans h.1
  exact ⟨(Real.le_sqrt a'.le ((sq_nonneg _).trans low')).mpr low',
    Real.sqrt_le_iff.mpr ⟨d'.le,h.2.trans c'⟩⟩

end I
end SharpRight.Secant
