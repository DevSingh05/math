import Tube14
import Offset14Stable
import Scalene14Sharp
import Pair14
import Search14All
import Oblique14Span
import Oblique14Sharp
/-! Exclusions for arbitrary equators, independent pole heights,
independent pole displacements and perturbations in all coordinates.
The remaining global comparison is kept explicit. -/
noncomputable section
namespace Five.Passage14
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 5100000
set_option maxRecDepth 34000

inductive Region : Solid → Prop
  | around {Q : Solid} {h b : ℝ}
      (ph : 0 < h) (pb : 0 < b) (f : Meter.Full Q)
      (m : dist Q (Shape13.body h b) ≤ 0.000000076) : Region Q
  | shifted {h b x y u v : ℝ}
      (l : 1.095 ≤ h) (p : h ≤ 1.1177) (k : 1.095 ≤ b) (q : b ≤ 1.1177)
      (r : x^2+y^2 ≤ 0.18^2) (t : u^2+v^2 ≤ 0.18^2)
      (d : Offset14.gap (Offset14.big x y u v) h b) :
      Region (Ana12.model 1 x y h u v b)
  | perturb {Q : Solid} {h b x y u v : ℝ}
      (l : 1.095 ≤ h) (p : h ≤ 1.1177) (k : 1.095 ≤ b) (q : b ≤ 1.1177)
      (r : x^2+y^2 ≤ 0.18^2) (t : u^2+v^2 ≤ 0.18^2)
      (d : |h-b| ≤ 0.04*Offset14.big x y u v) (a : 0.00002 ≤ Offset14.big x y u v)
      (m : dist Q (Ana12.model 1 x y h u v b) ≤ 0.0000000017) : Region Q
  | thin {Q : Solid} {a h x y u v : ℝ}
      (m : Scalene14.Valid a h x y u v) (l : h ≤ 0.088)
      (d : dist Q (Scalene14.body a h x y u v) ≤ 0.0000007*min h (u+v)) : Region Q
  | balanced {a h x y u v : ℝ}
      (m : Scalene14.Valid a h x y u v) (l : h ≤ 0.154)
      (p : 1/3≤x ∧ x≤2/3) (q : h/3≤y ∧ y≤2*h/3)
      (t : u≤2*v ∧ v≤2*u) : Region (Scalene14.body a h x y u v)
  | prism {a h x y u p q v : ℝ} (m : Oblique14.Admissible a h x y u p q v)
      (room : 3.1 ≤ max u v ∨ u+v ≤ h/8 ∨ (h ≤ 0.10 ∧ 0.30 ≤ u+v ∧ u+v ≤ 0.70) ∨
        (a ≤ 1/2 ∧ 3 ≤ u ∧ 3 ≤ v)) :
      Region (Oblique14.family a h x y u p q v)
  | interval {x : Cells.E} (h : Cam.region Search14.box x) : Region (geom x)

theorem local_result {Q : Solid} (h : Region Q) : rigid Q := by
  cases h with
  | around ph pb f m => exact Tube14.all ph pb f m
  | shifted l p k q r t d => exact Offset14.all l p k q r t d
  | perturb l p k q r t d a m =>
      exact Shape13.trivial_rigid (Offset14.stable l p k q r t d a m)
  | thin m l d =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le
        (by linarith only [Origin.scale_interval.2]) (Scalene14.tube m l d).2.1)
  | balanced m l p q t =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le
        (by linarith only [Origin.scale_interval.2]) (Scalene14.balanced m l p q t).1)
  | prism m room =>
      apply Shape13.trivial_rigid
      rcases room with b|b|⟨a,b,c⟩|⟨a,b,c⟩
      · exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Oblique14.tall m b).1
      · exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Oblique14.low m b)
      · exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Oblique14.intermediate m a b c)
      · exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2])
          (Pair14.two_tall m.base.1 a m.right m.altitude m.lower m.upper b c).2.1
  | interval m =>
      exact Shape13.trivial_rigid (lt_of_lt_of_le
        (by linarith only [Origin.scale_interval.2]) (Search14.region m).2.1.2.1)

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
  rw [Passage13.counterexample_iff p t]
  constructor
  · rintro ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,bad⟩
    refine ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,?_,bad⟩
    intro Q h cp
    have f := Box7.genuine k.1.1
    apply bad
    exact (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0 < Origin.scale)).mp
      ((local_result h).1.trans_eq (Passage5.equal_of_copy cp))
  rintro ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,_,bad⟩
  exact ⟨B,j,q,l,s,o,x,k,m,w,e,g,r,bad⟩

#print axioms local_result
#print axioms disk_solution
#print axioms counterexample_iff
#print axioms Five.Tube14.movable
#print axioms Five.Offset14.neighborhood
#print axioms Five.Scalene14.all_heights
#print axioms Five.Search14.separation
#print axioms Five.Oblique14.tall
#print axioms Five.Pair14.two_tall
#print axioms Five.Strong13.all_five
#print axioms Five.Oblique14.Example.tight
#print axioms Five.Oblique14.Example.contrast
end Five.Passage14
