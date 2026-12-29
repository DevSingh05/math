import FrontierAttempt
/-! A camera atlas on real (not rounded) input boxes. At a cut the two
children share the cutting face, so they cover every real point. -/
namespace Five.Twin11
open Tetra FourVertex Cells Box7 Box7.Pack Cam
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

def lowerPart (B : Box) (i : Fin 8) (k : ℤ) : Box :=
  ⟨B.lo, Function.update B.hi i k⟩
def upperPart (B : Box) (i : Fin 8) (k : ℤ) : Box :=
  ⟨Function.update B.lo i k, B.hi⟩

noncomputable section
def success (P : Solid) :=
  Meter.Full P ∧ 1.00722384 ≤ number (hull P) ∧
  passes (hull P) (Origin.scale + 13000/1000000000000)
def wins (B : Box) :=
  ∀ x : Cells.E, region B x → success (geom x)

theorem leaf {B : Box} (c : Camera) (h : checked B c) (d : rich B) : wins B := by
  intro x m
  obtain ⟨p,_,q⟩ := clear h d m
  exact ⟨p, Five.lower p (by norm_num) (real_box h m), q⟩

theorem join {B : Box} (i : Fin 8) (k : ℤ)
    (a : wins (lowerPart B i k)) (b : wins (upperPart B i k)) : wins B := by
  intro x h
  rcases le_total (1000000000000*x i) (k:ℝ) with f|f
  · apply a
    intro j
    by_cases e : j=i
    · subst j
      simpa [lowerPart] using And.intro (h i).1 f
    simpa [lowerPart,e] using h j
  · apply b
    intro j
    by_cases e : j=i
    · subst j
      simpa [upperPart] using And.intro f (h i).2
    simpa [upperPart,e] using h j

theorem eliminated {B : Box} (s : wins B) {q : Node} (k : InBox q B)
    {x : Cells.E} (d : Atlas.Core x) (m : Atlas.close x q) :
    Origin.scale < number (hull (geom x)) := by
  have r : region B (grid Atlas.N q) := by
    intro i
    norm_num [grid,Atlas.N]
    have u : (B.lo i:ℝ) ≤ q i := by exact_mod_cast (k i).1
    have v : (q i:ℝ) ≤ B.hi i := by exact_mod_cast (k i).2
    constructor <;> linarith only [u,v]
  exact Box7.from_remote (Box7.genuine d.1.1) d.2
    (show 0 < 1/(Atlas.N:ℝ) by norm_num [Atlas.N])
    (by norm_num [Atlas.N]) m (by simpa [Atlas.N,show (13000:ℝ)/1000000000000=13000*(1/1000000000000) by ring] using (s _ r).2.2)
#print axioms leaf
#print axioms join
#print axioms eliminated
end
end Five.Twin11
