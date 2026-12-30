import Radon15Bounds
import Drift15
import Hunt15
/-! The remaining comparison is equivalent to a four-parameter test
over a bounded pole chart. This theorem does not assert that the
test has a solution everywhere in that chart. -/
noncomputable section
namespace Five.Passage15
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
open Oblique14 (family)
open Chord15 (Cross chord)
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000

inductive Region : Solid → Prop
  | prior {P : Solid} (m : Passage14.Region P) : Region P
  | drift {h b x y u v : ℝ} (ph : 0<h) (hi : h≤1.11765) (pb : 0<b) (bi : b≤1.11765)
      (m : Drift15.allowed x y u v) : Region (Ana12.model 1 x y h u v b)
  | strip {a h x y u p q v W D : ℝ} (g : Strip15.Strip h u v y q W)
      (d : |p-x| ≤ D ∨ W ≤ 0.0086*D) (b : Strip15.Room (u+v) W D) :
      Region (family a h x y u p q v)
  | shear {a h x y u p q v w : ℝ} (m : Hunt15.Shear a h x y u p q v w) :
      Region (family a h x y u p q v)
  | outside {x : Cells.E} (h : Cam.region Hunt15.box x ∨ Cam.region Hunt15.Test.box x) :
      Region (geom x)
  | long {P : Solid} {A : ℝ} (f : Meter.Full P) (m : Chord15.Meets P)
      (d : 0<dist (P 4) (P 3)) (e : Chord15.Size P A)
      (l : 7.89*A ≤ dist (P 4) (P 3)) : Region P
  | tilted {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
      (b : Origin.scale < chord x y u p q v / (1+(u+v)/h)) :
      Region (family a h x y u p q v)

theorem local_result {Q : Solid} (h : Region Q) : rigid Q := by
  cases h with
  | prior m => exact Passage14.local_result m
  | drift ph hi pb bi m => exact Drift15.all ph hi pb bi m
  | strip g d b =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Strip15.sufficient g d b))
  | shear m =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Hunt15.shear m))
  | outside h =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Hunt15.outside h).2.1)
  | long f m d e l =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Chord15.long f m d e l))
  | tilted m b => exact Shape13.trivial_rigid (b.trans_le (Chord15.tilted m))

theorem disk_solution {Q : Solid} (f : Meter.Full Q) (h : Region Q) :
    Passage13.sufficient Q :=
  (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0 < Origin.scale)).mp
    (local_result h).1

def remaining (P : Solid) := ∀ Q, Region Q → ¬ Passage5.Copy P Q

theorem counterexample_iff (p : Plan) (t : Lift10.Trace) :
    ¬Passage5.Target ↔
    ∃ B ∈ Lift10.runTrace p t, ∃ q : Node, InBox q B ∧ screenQ N q ∧ order q ∧
      ∃ x, Atlas.Core x ∧ close x q ∧ Passage13.unseen q x ∧
        Passage5.Global.Outstanding (geom x) ∧
        IsGreatest Passage5.Global.universalNumbers (number (hull (geom x))) ∧
        1 + 1/10^24 < number (hull (geom x)) ∧ remaining (geom x) ∧
        ¬Passage13.sufficient (geom x) := by
  rw [Passage14.counterexample_iff p t]
  constructor
  · rintro ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,old,bad⟩
    refine ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,?_,bad⟩
    intro Q h cp
    have f := Box7.genuine k.1.1
    apply bad
    exact (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0 < Origin.scale)).mp
      ((local_result h).1.trans_eq (Passage5.equal_of_copy cp))
  rintro ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,unseen,bad⟩
  exact ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,fun Q h => unseen Q (.prior h),bad⟩


structure Window (a h x y u p q v : ℝ) : Prop where
  cross : Cross a h x y u p q v
  altitude : h≤0.8661
  lower : 0.0086*max 1 (chord x y u p q v)<min h (u+v)
  upper : chord x y u p q v<7.89
  angle : chord x y u p q v < Origin.scale*(1+(u+v)/h)
  bounds : Radon15.box x y u p q v h (chord x y u p q v)
  left : remaining (family a h x y u p q v)

theorem window_of_low {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
    (bad : number (hull (family a h x y u p q v))<Origin.scale) :
    Window a h x y u p q v := by
  have f : Meter.Full (family a h x y u p q v) := Oblique14.full m.ph m.pu
  have e := Chord15.length_eq a h x y u p q v
  have d := Chord15.chord_pos m
  have low := bad.trans (show Origin.scale < 1.0073 by linarith only [Origin.scale_interval.2])
  refine ⟨m,?_,Radon15.widths m low,?_,?_,Radon15.coordinates m,?_⟩
  · nlinarith only [m.l,m.b,sq_nonneg (a-1/2)]
  · by_contra! z
    have l := Chord15.long f m.meet (by rw [e];exact d) (Chord15.size_one m) (by rw [e, mul_one];exact z)
    linarith only [l,bad,Origin.scale_interval.2]
  · have g := div_pos (add_pos m.pu m.pv) m.ph
    exact (div_lt_iff₀ (by positivity)).mp ((Chord15.tilted m).trans_lt bad)
  intro Q h c
  exact bad.not_ge ((local_result h).1.trans_eq (Passage5.equal_of_copy c))

theorem window_iff : Passage5.Target ↔ ∀ a h x y u p q v : ℝ,
    Window a h x y u p q v → Passage13.sufficient (family a h x y u p q v) := by
  have pos : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  constructor
  · intro t a h x y u p q v w
    exact Passage13.four_parameters.mp t _ (Oblique14.full w.cross.ph w.cross.pu)
  intro test
  by_contra bad
  obtain ⟨m,P,_,_,f,e,k,b⟩ := Passage5.Global.optimal_attained
  have lt : m<Origin.scale := by
    by_contra! j
    exact bad (Passage5.target_iff_all.mpr (fun Q h => j.trans (b.1 Q h)))
  obtain ⟨a,h,x,y,u,p,q,v,z,g⟩ := Radon15.normal_form f e
  have low := (g.trans k).trans_lt lt
  exact low.not_ge ((Disk13.at_least (Oblique14.full z.ph z.pu) pos).mpr
    (test _ _ _ _ _ _ _ _ (window_of_low z low)))

#print axioms local_result
#print axioms counterexample_iff
#print axioms disk_solution
#print axioms window_of_low
#print axioms window_iff
#print axioms Radon15.normal_form
#print axioms Chord15.Roll.contrast
#print axioms Strip15.sharp
#print axioms Drift15.concentration
#print axioms Hunt15.exterior
#print axioms Strong13.all_five
end Five.Passage15
