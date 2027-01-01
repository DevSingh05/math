import AxisFree20
/-! Keep the distance between moving pole images explicit throughout. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {P W : Solid} {w : Radon5.Data} {s a h x y u p q v : ℝ}
  {A B c d n : Space} {t : Plane}

def apart (P : Solid) (s : ℝ) (i j : Vertex) :=
  ∃ W n, Valid P W s n ∧ 0<separation W n i j

theorem apart_iff (ps : 0<s) (i j : Vertex) :
    apart P s i j ↔ ∃ c d, Add18.fits P s c d ∧ 0<Add18.sq c d (P i-P j) := by
  constructor
  · rintro ⟨W,n,h,l⟩
    obtain ⟨c,d,f,r⟩ := recover h
    rw [r] at l
    exact ⟨c,d,f,pos_of_mul_pos_right l (by positivity)⟩
  rintro ⟨c,d,⟨plug,A,B,t,host,e⟩,pos⟩
  obtain ⟨E,x,y⟩ := Tetra.Expansion.extend host
  have k : E 2≠0 := by
    intro z
    have l : ⟪E 2,E 2⟫=1 := by simp
    rw [z] at l;simp at l
  have p : ⟪A,E 2⟫=0 := by rw [←x];simp [E.inner_eq_ite]
  have q : ⟪B,E 2⟫=0 := by rw [←y];simp [E.inner_eq_ite]
  choose W inside m using fun i => Contact13.lift_point P A B (e i)
  have u : Mapped P W s A B c d t := m
  refine ⟨W,_,⟨inside,k,pack u host plug p q⟩,?_⟩
  rw [projects u host p q]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr k)) (sq_pos_of_pos ps)) pos

theorem chamber (z : Add18.Region a h x y u p q v)
    (g : Radon5.Relation (family a h x y u p q v) w) :
    let P := family a h x y u p q v
    ∃ W, Valid P W Origin.scale (result w W) ∧
      ‖result w W‖^2 * Origin.scale^2 * 0.05^2 < separation W (result w W) 4 3 := by
  intro P
  have e := Add18.chamber z
  have j : Meter.Full P := Oblique14.full (by linarith only [e.hl]) e.low.ul
  have ps : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  have hi : Origin.scale<number (hull P) :=
    lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Add18.contrast z).1
  obtain ⟨W,h⟩ := every_smaller j g ps hi
  obtain ⟨c,d,f,r⟩ := recover h
  refine ⟨W,h,?_⟩
  rw [r]
  exact mul_lt_mul_of_pos_left (Add18.separated z (by linarith only [Origin.scale_interval.1]) f)
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h.2.1)) (sq_pos_of_pos ps))

theorem mandatory {i : Orbit16.Index} (z : Passage19.Remaining i a h x y u p q v)
    (hi : Origin.scale<s) (m : Valid (family a h x y u p q v) W s n) :
    0<separation W n 4 3 := by
  have ps : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  obtain ⟨c,d,f,r⟩ := recover m
  rw [r]
  apply mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr m.2.1)) (sq_pos_of_pos (ps.trans hi)))
  rw [Add18.sq]
  by_contra! bad
  apply z.no_lifts
  apply (Lift19.chords z.prior.prior.domain.cross ps).mp
  refine ⟨s,c,d,hi,f,?_,?_⟩ <;> nlinarith only [bad,sq_nonneg ⟪c,family a h x y u p q v 4-family a h x y u p q v 3⟫,
    sq_nonneg ⟪d,family a h x y u p q v 4-family a h x y u p q v 3⟫]
#print axioms apart_iff
#print axioms chamber
#print axioms mandatory
end Five.Lift20
