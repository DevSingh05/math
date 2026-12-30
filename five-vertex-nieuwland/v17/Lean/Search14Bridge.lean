import Search14Region
import Search14Example
import Search14Side50
import Search14Side51

/-! Restate the polar and feasible certificates on the actual five-vertex shapes. -/
noncomputable section
namespace Five.Search14
open Tetra Tetra.Expansion FourVertex Cells Box7 Box7.Pack Atlas Vertex13
set_option maxHeartbeats 5200000
set_option maxRecDepth 35000

def H (t : ℝ) := Panel13.image (solid t) (embed Example.a) (embed Example.b)
def signed (up : Bool) := if up then Example.d else -Example.d
def Q (t : ℝ) (up : Bool) := Panel13.image (solid t) (embed Example.c) (embed (signed up))
def scores (t : ℝ) (up : Bool) : Set ℝ :=
  {s | ∃ z : Vec, Panel13.fits (H t) (Q t up) z ∧ sqr z=s}
def reaches (t r : ℝ) := ∃ up s, s ∈ scores t up ∧ r^2 ≤ s

lemma hostOrtho : Ortho2 (embed Example.a) (embed Example.b) :=
  (orthoQ_iff _ _).mp Example.host_frame.1

lemma plugOrtho (up : Bool) : Ortho2 (embed Example.c) (embed (signed up)) := by
  apply (orthoQ_iff _ _).mp
  cases up <;> decide +kernel

lemma cast_frame {t : ℝ} {q : Node} {a b : Fin 3 → ℚ} {p : Shadow}
    (e : profile t=grid N q) (r : ∀ i, p i=shotQ a b (gridQ N q i)) :
    Panel13.image (solid t) (embed a) (embed b)=castP p := by
  funext i
  change shot (embed a) (embed b) (geom (profile t) i) = transQ (p i)
  rw [e,r,shotQ_cast,gridQ_cast]

lemma chart {t : ℝ} {up : Bool} {v a : Shadow} {d : ℚ} {z : VecQ} {q : Node}
    (p : 0.49 ≤ t ∧ t ≤ 0.51)
    (e : profile t=grid N q)
    (h : ∀ i, v i=shotQ Example.a Example.b (gridQ N q i))
    (k : ∀ i, a i=shotQ Example.c (signed up) (gridQ N q i))
    (f : inside v a z ∧ sqQ z=d)
    (roof : ∀ w, Panel13.fits (castP v) (castP a) w → sqr w ≤ (d:ℝ)) :
    IsGreatest (scores t up) (d:ℝ) := by
  have x : H t=castP v := cast_frame e h
  have y : Q t up=castP a := cast_frame e k
  have w : Panel13.wide (H t) := Panel13.wide_image (entire p).1 hostOrtho
  rw [x] at w
  refine ⟨⟨castV z,?_,by rw [sq_ok,f.2]⟩,?_⟩
  · rw [x,y];exact lower w f.1
  rintro s ⟨a,k,rfl⟩
  rw [x,y] at k
  exact roof a k

lemma score_value {t s : ℝ} {up : Bool} (h : 0.49 ≤ t ∧ t ≤ 0.51)
    (f : s ∈ scores t up) (pos : 0 < s) :
    Real.sqrt s ≤ number (hull (solid t)) := by
  obtain ⟨w,k,rfl⟩ := f
  exact Five.lower (entire h).1 (Real.sqrt_pos.mpr pos)
    (recover hostOrtho (plugOrtho up) k pos)
#print axioms chart
end Five.Search14
