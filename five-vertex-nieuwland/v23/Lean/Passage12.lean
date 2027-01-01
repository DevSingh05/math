import Uniform12
import Shape12Screen
import Shape12Pentagon
import Ana12Sharp
import Bulk12Stable

/-! The proved uniform improvement and the remaining sharp comparison.
The lower-bound question does not require a uniqueness assumption. -/
noncomputable section
namespace Five.Passage12
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 5200000
set_option maxRecDepth 40000

def waiting (q : Node) (x : Cells.E) :=
  Passage11.pending q ∧ Lift10.avoid x ∧ ¬ Geo11.thinDisk x ∧
  ¬ Shape12.skip q ∧ (∀ b ∈ Bulk12.boxes, ¬ InBox q b) ∧
  ∀ u : ℝ, u^2=1 → ¬ Ana12.strip x u

lemma necessary {q : Node} {x : Cells.E}
    (m : Atlas.Core x) (d : close x q) (bad : ¬rigid (Cells.geom x)) :
    waiting q x := by
  have l : number (hull (Cells.geom x)) ≤ Origin.scale := by
    by_contra! g
    exact bad ⟨g.le,fun e => (g.not_ge e).elim⟩
  obtain ⟨g,k⟩ := Passage11.necessary m d bad
  refine ⟨g,Lift10.avoids (Box7.genuine m.1.1) bad,k,?_,?_,?_⟩
  · intro p
    linarith only [l,Origin.scale_interval.2,Shape12.screen m d p]
  · intro b i h
    exact (Bulk12.reject i h m d).not_ge l
  intro u e h
  have high := (Ana12.exclude m.1 e h).1
  unfold Ana12.S at high
  linarith only [high,l,Origin.scale_interval.2]

/-- A possible failure of the lower bound has a global minimizer
surviving every tested screen, not just a sequence at infinity. -/
theorem counterexample_iff (p : Plan) (t : Lift10.Trace) :
    ¬ Passage5.Target ↔
      ∃ b ∈ Lift10.runTrace p t, ∃ q : Node, InBox q b ∧ screenQ N q ∧ order q ∧
        ∃ x : Cells.E, Atlas.Core x ∧ close x q ∧ waiting q x ∧
          Passage5.Global.Outstanding (Cells.geom x) ∧
          IsGreatest Passage5.Global.universalNumbers (number (hull (Cells.geom x))) ∧
          1 + 1/10^28 < number (hull (Cells.geom x)) ∧
          number (hull (Cells.geom x)) < Origin.scale := by
  constructor
  · intro h
    obtain ⟨m,P,_,_,f,_,eq,best⟩ := Passage5.Global.optimal_attained
    have low : m < Origin.scale := by
      by_contra! g
      exact h (Passage5.target_iff_all.mpr (fun Q k => g.trans (best.1 Q k)))
    obtain ⟨x,k,g,_,ball⟩ := Zone.normalize f
      (by linarith only [eq,low,Origin.scale_interval.2])
    have ex := g.trans eq
    have strict := ex.trans_lt low
    have bad : ¬ rigid (Cells.geom x) := fun v => strict.not_ge v.1
    obtain ⟨q,_,screen,d⟩ := rounded_core k.1 (n:=N) (by norm_num [N])
    have s := (screenQ_iff N q).mpr screen
    have mc : Atlas.Core x := ⟨k,ball⟩
    have o := ordered k d
    obtain ⟨B,i,y⟩ := reach s o mc d bad (reduced k d) p
    obtain ⟨b,j,z⟩ := Lift10.survives s o mc d bad y t
    have fx := Box7.genuine k.1
    refine ⟨b,List.mem_flatMap.mpr ⟨B,i,j⟩,q,z,s,o,x,mc,d,necessary mc d bad,
      Passage5.Global.extra fx strict,ex.symm ▸ best,?_,strict⟩
    exact Uniform12.uniform _ fx
  rintro ⟨_,_,_,_,_,_,x,k,_,_,_,_,_,lt⟩ h
  exact lt.not_ge (Passage5.target_iff_all.mp h _ (Box7.genuine k.1.1))

theorem outstanding (p : Plan) (t : Lift10.Trace) :
    (Passage5.Target ∧ ∀ P : Solid, Meter.Full P →
      number (hull P) ≤ Origin.scale → Passage5.SameShape P) ↔
    ∀ b ∈ Lift10.runTrace p t, ∀ q, InBox q b → screenQ N q → order q →
      ∀ x, Atlas.Core x → close x q → waiting q x → rigid (geom x) := by
  rw [Passage11.outstanding p t]
  constructor
  · exact fun h b i q k s o x m d w => h b i q k s o w.1 x m d w.2.1 w.2.2.1
  intro h b i q k s o _ x m d _ _
  by_contra bad
  exact bad (h b i q k s o x m d (necessary m d bad))

#print axioms counterexample_iff
#print axioms outstanding
#print axioms Five.Uniform12.all_five
#print axioms Five.Uniform12.strict_minimum
#print axioms Five.Shape12.screen
#print axioms Five.Shape12.Pentagon.lower
#print axioms Five.Ana12.fixed_iff
#print axioms Five.Ana12.central
#print axioms Five.Bulk12.all
#print axioms Five.Bulk12Pair.stable
end Five.Passage12
