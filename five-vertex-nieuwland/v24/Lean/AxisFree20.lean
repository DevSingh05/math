import Balance20
/-! With any spare scale, the normal can always be eliminated.
At exact contact we retain the exceptional zero-resultant case. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {P W : Solid} {s r : ℝ} {a b c d n : Space} {v : Plane} {w : Radon5.Data}

theorem shrink (ps : 0<s) (lt : s<r) (f : Meter.Full P) (g : Radon5.Relation P w)
    (fit : Add18.fits P r c d) :
    ∃ Z, Valid P Z s (result w Z) ∧ ∀ i j,
      separation Z (result w Z) i j=‖result w Z‖^2*s^2*Add18.sq c d (P i-P j) := by
  obtain ⟨plug,a,b,t,host,fin⟩ := fit
  choose W hW proj using fun i => Contact13.lift_point P a b (fin i)
  let q := s/r
  have pr := ps.trans lt
  have q0 : 0<q := div_pos ps pr
  have q1 : 0<1-q := sub_pos.mpr ((div_lt_one pr).mpr lt)
  obtain ⟨Y,hY,hp,nz⟩ := vary (W:=fun i => q • W i) g q1 f host
  let Z : Solid := fun i => q • W i+(1-q) • Y i
  have inside (i) : Z i∈hull P :=
    (convex_convexHull ℝ _) (hW i) (hY i) q0.le q1.le (by ring)
  have m : Mapped P Z s a b c d (q • t+(1-q) • shot a b (Y 0)) := by
    intro i
    have e : shot a b (Z i)=q • shot a b (W i)+(1-q) • shot a b (Y i) := by
      ext <;> simp [shot,Z,inner_add_right,real_inner_smul_right]
    rw [e,proj,hp,smul_add,smul_smul,show q*r=s from div_mul_cancel₀ _ pr.ne',add_assoc]
  obtain ⟨k,l⟩ := axis_of_map g m
  exact ⟨Z,⟨inside,nz,pack m host plug k l⟩,projects m host k l⟩

theorem every_smaller (f : Meter.Full P) (g : Radon5.Relation P w)
    (ps : 0<s) (lo : s<number (hull P)) : intrinsic P w s := by
  obtain ⟨a,b,c,d,t,h,k,l⟩ := Contact13.attain P f
  obtain ⟨Z,j,_⟩ := shrink (c:=c) (d:=d) ps lo f g ⟨k,a,b,t,h,l⟩
  exact ⟨Z,j⟩

theorem lower (f : Meter.Full P) (ps : 0<s) (z : intrinsic P w s) :
    s ≤ number (hull P) := by
  obtain ⟨W,h⟩ := z
  exact Five.lower f ps (equivalence.mpr ⟨W,_,h⟩)

theorem all_scales (f : Meter.Full P) (g : Radon5.Relation P w) :
    s ≤ number (hull P) ↔ ∀ r : ℝ, 1<r → r<s → intrinsic P w r := by
  constructor
  · exact fun h r p q => every_smaller f g (zero_lt_one.trans p) (q.trans_le h)
  intro u
  by_contra! bad
  obtain ⟨r,hi,hr⟩ := exists_between bad
  have e := (Uniform.above_one P f).trans hi
  exact hi.not_ge (lower f (zero_lt_one.trans e) (u r e hr))

theorem strict_iff (f : Meter.Full P) (g : Radon5.Relation P w) (ps : 0<s) :
    s < number (hull P) ↔ ∃ r>s, intrinsic P w r := by
  constructor
  · intro h
    obtain ⟨r,pr,k⟩ := exists_between h
    exact ⟨r,pr,every_smaller f g (ps.trans pr) k⟩
  rintro ⟨r,e,h⟩
  exact e.trans_le (lower f (ps.trans e) h)

theorem exact_scale (f : Meter.Full P) (ps : 0<s) :
    s ≤ number (hull P) ↔ certificate P s := by
  constructor
  · intro h
    rcases h.eq_or_lt.symm with lt|eq
    · obtain ⟨w,g⟩ := Radon5.find P
      obtain ⟨W,j⟩ := every_smaller f g ps lt
      exact ⟨W,_,j⟩
    rw [eq];exact equivalence.mp (Contact13.attain P f)
  exact fun h => Five.lower f ps (equivalence.mpr h)
#print axioms shrink
#print axioms every_smaller
#print axioms all_scales
#print axioms strict_iff
#print axioms exact_scale
end Five.Lift20
