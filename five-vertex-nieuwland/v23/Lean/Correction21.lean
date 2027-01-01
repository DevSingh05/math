import Path21
/-! Fixed oblique views work on the entire closed box after a
correction at the corners. The pole widths cost nothing beyond
the endpoint evaluations. -/
noncomputable section
namespace Five.Tilt21
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open Curve21 Bulk20
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000

def scale : ℝ := 1.00722384
theorem pos : 0<scale := by norm_num [scale]
theorem high : Origin.scale<scale := by unfold scale;linarith only [Origin.scale_interval.2]

def safe (b : Box) (c f : Space) := Ortho2 c f ∧
  corners b (fun a h d e t => value c f a h d e t + 4*b.r^2≤h/scale)

variable {a h x y u p q v d e t : ℝ} {b : Box} {c f : Space}
attribute [local irreducible] value

lemma flat {g : ℝ → ℝ} {z x k C : ℝ} (d : |z-x|≤k) (l : control 0 g)
    (tests : ∀ w, atEnd x k w → g w≤C) : g z≤C := by
  refine between (g:=fun _ => C) l (constant 0 (-C) le_rfl) le_rfl d ?_ ?_
  · simpa only [zero_mul,add_zero] using tests _ (.inl rfl)
  simpa only [zero_mul,add_zero] using tests _ (.inr rfl)

theorem correct (ok : safe b c f) (loc : contains b a h d e t) :
    scale*value c f a h d e t≤h := by
  obtain ⟨o,g⟩ := ok
  obtain ⟨aa,hh,dd,ee,tt⟩ := loc
  have inner (A H : ℝ) (l : atEnd b.a b.r A) (m : atEnd b.h b.r H) :
      value c f A H d e t ≤ H/scale-4*b.r^2 := by
    apply flat dd (pole_d c f A H e t)
    intro D n
    apply flat ee (pole_e c f A H D t)
    intro E j
    apply flat tt (pole_t c f A H D E)
    exact fun T k => le_sub_iff_add_le.mpr (g A H D E T l m n j k)
  have cost (A : ℝ) (l : atEnd b.a b.r A) :
      value c f A h d e t+2*b.r^2≤h/scale := by
    have p : control 0 (fun H => -(H/scale-2*b.r^2)) := by
      intro X Y z _ _
      unfold Curve21.mix
      apply le_of_eq;ring
    rw [←le_sub_iff_add_le]
    apply between (g:=fun H => H/scale-2*b.r^2) (altitude o A d e t) p (by norm_num) hh
    · linarith only [inner A _ l (.inl rfl)]
    linarith only [inner A _ l (.inr rfl)]
  rw [mul_comm,←le_div_iff₀ pos]
  exact between (g:=fun _ => h/scale) (apex o h d e t) (constant 0 (-(h/scale)) le_rfl) (by norm_num)
    aa (cost _ (.inl rfl)) (cost _ (.inr rfl))

theorem placed (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (ok : safe b c f) :
    Add18.fits (family a h x y u p q v) scale c f :=
  trial m ok.1 pos (correct ok loc)

theorem entire (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (ok : safe b c f) :
    scale ≤ number (hull (family a h x y u p q v)) :=
  Tilt21.lower m ok.1 pos (correct ok loc)

theorem distinct (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (ok : safe b c f) :
    let P := family a h x y u p q v
    ∀ w,Radon5.Relation P w → Passage20.separated P w Origin.scale := by
  intro P w k
  exact Passage20.compress (Lift20.turn_all (Oblique14.full m.ph m.pu) k Passage20.pos
    (high.trans_le (entire m loc ok)))
#print axioms correct
#print axioms entire
#print axioms distinct
end Five.Tilt21
