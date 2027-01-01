import Passive23
/-! A closed box in the five active coordinates and an arbitrary
rectangular subregion of the three remaining coordinates.
The same argument allows either camera to be tilted. -/
noncomputable section
namespace Five.Box23
open Tetra FourVertex Real Segment23 Opening23
open Bulk20 (Box atEnd corners contains)
open Grid16 (unit point)
open Curve21 (control)
open Cost23 (bill)
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
attribute [local irreducible] bill

structure Span where
  mid : ℝ
  rad : ℝ

def Span.mem (q : Span) (x : ℝ) := |x-q.mid|≤q.rad
def Span.edge (q : Span) (x : ℝ) := atEnd q.mid q.rad x

def loss (b : Box) (c : Cut) := (|c.cam.X.2|+|c.cam.p.1|)*b.r^2
def active (c : Cut) (b : Box) (α β r : ℝ) :=
  corners b (fun a h d e t => ∀ i j k, bill c i j k a h d e t α β r+loss b c≤0)
def certify (c : Cut) (b : Box) (U V W : Span) :=
  ∀ α β r, U.edge α → V.edge β → W.edge r → unit β → active c b α β r

variable {U V W : Span} {a h d e t α β r : ℝ} {b : Box} {c : Cut}
lemma interpolate (loc : contains b a h d e t) (g : unit β) (ok : active c b α β r) :
    ∀ i j k,bill c i j k a h d e t α β r≤0 := by
  obtain ⟨aa,hh,dd,ee,tt⟩ := loc
  intro i j k
  have sub (A H : ℝ) (x : atEnd b.a b.r A) (y : atEnd b.h b.r H) :
      bill c i j k A H d e t α β r ≤ -loss b c := by
    apply Tilt21.flat dd (Cost23.horizontal c i j k A H e t α β r)
    intro D o
    apply Tilt21.flat ee (Cost23.transverse c i j k A H D t α β r)
    intro E n
    apply Tilt21.flat tt (Cost23.vertical c i j k A H D E α β r)
    intro T l
    linarith only [ok A H D E T x y o n l i j k]
  have sub2 (A : ℝ) (x : atEnd b.a b.r A) :
      bill c i j k A h d e t α β r + |c.cam.X.2| *b.r^2 ≤ 0 := by
    rw [←le_sub_iff_add_le]
    refine Curve21.between (g:=fun _ => 0-|c.cam.X.2| *b.r^2)
      (Cost23.alt c i j k A d e t α β r g) (Curve21.constant 0 _ le_rfl) (abs_nonneg _) hh ?_ ?_
    · have z := sub A _ x (Or.inl rfl)
      unfold loss at z
      linarith only [z]
    have z := sub A _ x (Or.inr rfl)
    unfold loss at z
    linarith only [z]
  exact Curve21.between (g:=fun _ => 0) (Cost23.apex c i j k h d e t α β r g)
    (Curve21.constant 0 0 le_rfl) (abs_nonneg _) aa (sub2 _ (Or.inl rfl)) (sub2 _ (Or.inr rfl))

theorem placement (loc : contains b a h d e t) (ph : 0<h)
    (i0 : U.mem α) (i1 : V.mem β) (i2 : W.mem r)
    (fit : ∀ y,V.edge y → unit y) (ok : certify c b U V W) :
    Witness (point a h d e t α β r) Grid16.trial := by
  apply Cost23.sound (c:=c) ph
  intro i j k
  apply Tilt21.flat (x:=U.mid) (k:=U.rad) i0 (Cost23.across c i j k a h d e t β r)
  intro z u
  apply Tilt21.flat (x:=V.mid) (k:=V.rad) i1 (Cost23.up c i j k a h d e t z r)
  intro l v
  apply Tilt21.flat (x:=W.mid) (k:=W.rad) i2 (Cost23.split c i j k a h d e t z l)
  intro m w
  exact interpolate loc (fit l v) (ok z l m u v w (fit l v)) i j k
#print axioms interpolate
#print axioms placement
end Five.Box23
