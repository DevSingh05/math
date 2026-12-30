import Tube14Transfer
/-! A common absolute tolerance, measured in equator-radius units, across
the entire unbounded positive quadrant of pole heights. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Box7
open Shape13 (body)
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

def reflected (Q : Solid) : Solid :=
  fun i => Zone.flipZ (Q (Equiv.swap (3:Vertex) 4 i))
theorem mirror (h b : ℝ) : body b h = reflected (body h b) := by
  funext i
  rw [reflected,Zone.flipZ_at]
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [Equiv.swap_apply_def,Shape13.body,Ana12.model,Ana12.A,Ana12.B,Ana12.C]

theorem all {h b : ℝ} (ph : 0<h) (pb : 0<b)
    {Q : Solid} (f : Meter.Full Q) (m : dist Q (body h b) ≤ 0.000000076) :
    Origin.scale ≤ number (hull Q) ∧ (number (hull Q) ≤ Origin.scale → Passage5.SameShape Q) := by
  rcases le_total h b with o|o
  · exact sorted ph o f m
  let σ := Equiv.swap (3:Vertex) 4
  have full : Meter.Full (Q ∘ σ) := by unfold Meter.Full;rw [Meter.reindex];exact f
  have fr : Meter.Full (reflected Q) := by
    have t := Meter.full_move full Zone.flipZ (by norm_num : (0:ℝ)<1)
    unfold reflected
    simpa [σ,Function.comp_apply] using t
  have small : dist (reflected Q) (body b h) ≤ 0.000000076 := by
    rw [mirror]
    apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤0.000000076)).mpr
    intro i
    rw [reflected,reflected,Zone.flipZ.isometry.dist_eq]
    exact (dist_le_pi_dist Q (body h b) _).trans m
  have s := sorted pb o fr small
  have eq : number (hull (reflected Q)) = number (hull Q) := by
    have k := Move.rebase Zone.flipZ (by norm_num : (1:ℝ) ≠ 0) (Q ∘ σ)
    rw [Meter.reindex] at k
    unfold reflected
    simpa [σ,Function.comp_apply] using k
  refine ⟨s.1.trans_eq eq,fun l => ?_⟩
  apply Box7.pull Q 1 one_pos Zone.flipZ σ
  have k := s.2 (eq.trans_le l)
  unfold reflected at k
  simpa [σ] using k

theorem individual {h b : ℝ} (ph : 0<h) (pb : 0<b) {Q : Solid} (f : Meter.Full Q)
    (m : ∀ i, dist (Q i) (body h b i) ≤ 0.000000076) : rigid Q :=
  all ph pb f ((dist_pi_le_iff (by norm_num : (0:ℝ)≤0.000000076)).mpr m)

def perturbed (A B C D E : Space) : Solid := ![A,B,C,D,E]
theorem movable {h b : ℝ} (ph : 0<h) (pb : 0<b)
    (A B C D E : Space)
    (a : dist A Ana12.A ≤ 0.000000076)
    (c : dist B Ana12.B ≤ 0.000000076)
    (d : dist C Ana12.C ≤ 0.000000076)
    (e : dist D (!₂[0,0,-h]:Space) ≤ 0.000000076)
    (g : dist E (!₂[0,0,b]:Space) ≤ 0.000000076)
    (f : Meter.Full (perturbed A B C D E)) :
    Origin.scale ≤ number (hull (perturbed A B C D E)) ∧
    (number (hull (perturbed A B C D E)) ≤ Origin.scale →
      Passage5.SameShape (perturbed A B C D E)) := by
  apply individual ph pb f
  intro i
  fin_cases i <;> simp [perturbed,Shape13.body,Ana12.model] <;> assumption

#print axioms all
#print axioms individual
#print axioms movable
end Five.Tube14
