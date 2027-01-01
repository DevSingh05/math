import Guard
import Corners
/-! Twenty shifted planar membership tests imply a uniform result
on a closed box of five spatial vertices. -/
namespace Five.Halo
open Tetra Tetra.Expansion FourVertex Box7
set_option maxHeartbeats 6200000
set_option maxRecDepth 35000

def shift (v : RCard) (x y : ℚ) : RCard := {v with offset := v.offset+(x,y)}

def four (v : RCard) (q : Fin 8 → ℤ) (b : ℚ) :=
  check (shift v (-b) (-b)) 1000000000000 q 1.00722384 ∧
  check (shift v (-b) b) 1000000000000 q 1.00722384 ∧
  check (shift v b (-b)) 1000000000000 q 1.00722384 ∧
  check (shift v b b) 1000000000000 q 1.00722384

instance (v q b) : Decidable (four v q b) := by unfold four;infer_instance

noncomputable section
def center (q : Fin 8 → ℤ) := Cells.geom (Cells.grid 1000000000000 q)
variable {q : Fin 8 → ℤ} {v : RCard} {b x y : ℚ} {Q : Solid} {r : ℝ}

theorem shifted (g : check (shift v x y) 1000000000000 q 1.00722384) (i) :
    (1.00722384:ℝ) • shot (embed v.c) (embed v.d) (center q i)+transQ v.offset+((x:ℝ),(y:ℝ))
      ∈ panel (center q) (embed v.a) (embed v.b) := by
  have k := inside_of_signs (((check_iff _ _ _ _).mp g).2.2 i)
  have e : transQ (shift v x y).offset=transQ v.offset+((x:ℝ),(y:ℝ)) := by
    ext <;> simp [shift,transQ]
  rw [add_assoc,←e]
  norm_num only [Rat.cast_ofScientific] at k ⊢
  exact k

theorem robust (k : four v q b) (pr : 0<r) (gap : (1+1.00722384)*(1.733*r)<(b:ℝ))
    (h : neighborhood (center q) Q r) :
    Add18.fits Q 1.00722384 (embed v.c) (embed v.d) := by
  have a := (check_iff _ _ _ _).mp k.1
  have p : 0<(b:ℝ) := lt_trans (by positivity) gap
  apply guard (P:=center q) (w:=transQ v.offset) a.1 a.2.1 (by norm_num) (by positivity) gap (radius h pr)
  intro i e le
  apply square (convex_convexHull ℝ _) p _ _ e le
  rintro x y (rfl|rfl) (rfl|rfl)
  · simpa only [Rat.cast_neg,panel,shift] using shifted k.1 i
  · simpa only [Rat.cast_neg,panel,shift] using shifted k.2.1 i
  · simpa only [Rat.cast_neg,panel,shift] using shifted k.2.2.1 i
  exact shifted k.2.2.2 i

theorem neighborhood_lower (k : four v q b) (pr : 0<r)
    (gap : (1+1.00722384)*(1.733*r)<(b:ℝ))
    (h : neighborhood (center q) Q r) (f : Meter.Full Q) :
    1.00722384 ≤ number (hull Q) ∧
    ∀ w, Radon5.Relation Q w → Passage20.separated Q w Origin.scale := by
  obtain ⟨m,a,d,t,i,j⟩ := robust k pr gap h
  have l : 1.00722384 ≤ number (hull Q) :=
    Five.lower f (by norm_num) ⟨a,d,_,_,t,i,m,j⟩
  exact ⟨l,fun w g => Passage20.compress (Lift20.turn_all f g Passage20.pos
    (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) l))⟩
#print axioms shifted
#print axioms robust
#print axioms neighborhood_lower
end
end Five.Halo
