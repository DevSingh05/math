import Grid16Cube
/-! Closed interval proof of the projected-edge test. Cells need not
have the same side length and may touch coordinate hyperplanes. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000
variable {a h d e t x y u v p q α β r : ℝ}

structure I where
  lo : ℝ
  hi : ℝ

namespace I
def has (j : I) (x : ℝ) := j.lo≤x ∧ x≤j.hi
def floor2 (j : I) := (max 0 (max j.lo (-j.hi)))^2
def ceil2 (j : I) := (max |j.lo| |j.hi|)^2
def prod (j k : I) : I :=
  ⟨min (min (j.lo*k.lo) (j.lo*k.hi)) (min (j.hi*k.lo) (j.hi*k.hi)),
    max (max (j.lo*k.lo) (j.lo*k.hi)) (max (j.hi*k.lo) (j.hi*k.hi))⟩
def sub (j k : I) : I := ⟨j.lo-k.hi,j.hi-k.lo⟩
def left (j : I) : I := ⟨j.lo-1,j.hi-1⟩

variable {j k : I}
lemma powers (g : j.has x) : j.floor2≤x^2 ∧ x^2≤j.ceil2 := by
  rw [floor2,ceil2,←sq_abs x]
  constructor
  · apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le (abs_nonneg _) (max_le (g.1.trans (le_abs_self _))
      ((neg_le_neg g.2).trans (neg_le_abs _)))
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_le]
  exact ⟨(neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))).trans g.1,
    g.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

lemma times (f : j.has x) (g : k.has y) : (j.prod k).has (x*y) := by
  have kt (z : ℝ) :
      min (z*k.lo) (z*k.hi) ≤ z*y ∧ z*y ≤ max (z*k.lo) (z*k.hi) := by
    rcases le_total 0 z with p|p
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left g.1 p),
        (mul_le_mul_of_nonneg_left g.2 p).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left g.2 p),
      (mul_le_mul_of_nonpos_left g.1 p).trans (le_max_left _ _)⟩
  rcases le_total 0 y with p|p
  · exact ⟨(min_le_left _ _).trans ((kt j.lo).1.trans (mul_le_mul_of_nonneg_right f.1 p)),
      (mul_le_mul_of_nonneg_right f.2 p).trans ((kt j.hi).2.trans (le_max_right _ _))⟩
  exact ⟨(min_le_right _ _).trans ((kt j.hi).1.trans (mul_le_mul_of_nonpos_right f.2 p)),
    (mul_le_mul_of_nonpos_right f.1 p).trans ((kt j.lo).2.trans (le_max_left _ _))⟩
lemma minus (f : j.has x) (g : k.has y) : (j.sub k).has (x-y) :=
  ⟨sub_le_sub f.1 g.2,sub_le_sub f.2 g.1⟩
lemma shift (f : j.has x) : j.left.has (x-1) :=
  ⟨sub_le_sub f.1 le_rfl,sub_le_sub f.2 le_rfl⟩

def blade (a h d e t : I) := (a.floor2+h.floor2)*t.floor2+
  ((a.prod e).sub (h.prod d)).floor2
lemma edge_low {A H D E T : I}
    (a0 : A.has a) (h0 : H.has h) (d0 : D.has d) (e0 : E.has e) (t0 : T.has t) :
    blade A H D E T ≤ edge a h d e t := by
  refine add_le_add ?_ (powers (minus (times a0 e0) (times h0 d0))).1
  exact mul_le_mul (add_le_add (powers a0).1 (powers h0).1) (powers t0).1
    (sq_nonneg _) (by positivity)
end I

structure Cell where
  A : I
  H : I
  X : I
  Y : I
  T : I

namespace Cell
variable {b : Cell}
def contains (c : Cell) (a h d e t : ℝ) := c.A.has a ∧ c.H.has h ∧
  c.X.has d ∧ c.Y.has e ∧ c.T.has t
def low (c : Cell) := c.X.floor2+c.Y.floor2+c.T.floor2
def high (c : Cell) := c.X.ceil2+c.Y.ceil2+c.T.ceil2
def area (c : Cell) := c.H.hi*c.T.hi
def measure (c : Cell) := max (c.T.floor2+c.Y.floor2)
  (max (I.blade c.A c.H c.X c.Y c.T) (I.blade c.A.left c.H c.X c.Y c.T))
def accepts (c : Cell) :=
  0<c.measure ∧ test c.measure c.area c.low ∧ test c.measure c.area c.high

lemma interval (g : b.contains a h d e t) :
    b.low ≤ length2 d e t ∧ length2 d e t ≤ b.high := by
  obtain ⟨_,_,X,Y,T⟩ := g
  exact ⟨add_le_add (add_le_add (I.powers X).1 (I.powers Y).1) (I.powers T).1,
    add_le_add (add_le_add (I.powers X).2 (I.powers Y).2) (I.powers T).2⟩

lemma measured (g : b.contains a h d e t) :
    b.measure ≤ m2 a h d e t := by
  obtain ⟨A,H,X,Y,T⟩ := g
  exact max_le_max (add_le_add (I.powers T).1 (I.powers Y).1)
    (max_le_max (I.edge_low A H X Y T) (I.edge_low (I.shift A) H X Y T))

theorem accepted (m : Cross a h x y u p q v)
    (g : b.contains a h (p-x) (q-y) (u+v)) (ok : b.accepts) :
    trial ≤ number (hull (family a h x y u p q v)) :=
  fit m ok.1 (mul_le_mul g.2.1.2 g.2.2.2.2.2 (add_pos m.pu m.pv).le
      (m.ph.le.trans g.2.1.2)) (measured g)
    (interpolation (interval g).1 (interval g).2 ok.2.1 ok.2.2)

#print axioms accepted
end Cell
end Five.Grid16
