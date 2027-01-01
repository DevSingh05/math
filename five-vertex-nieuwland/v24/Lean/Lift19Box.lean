import Lift19Test
/-! Strict positivity for an interval of three squared side differences.
One comparison uses the upper end of a single interval and the lower
ends of the other two. Each real point can use its own ordering. -/
noncomputable section
namespace Five.Lift19
open Tetra Real
open Gram18 (Tri Order good)
open Grid16 (length2)
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000

def limit (U b c : ℝ) := U-b-c<0 ∨ (U-b-c)^2<4*b*c
def guarded (L U : Tri) :=
  (∀ i, 0<L i) ∧ limit (U 0) (L 1) (L 2) ∧
    limit (U 1) (L 0) (L 2) ∧ limit (U 2) (L 0) (L 1)

lemma largest {A B C u b c : ℝ} (pos : 0<b) (pc : 0<c)
    (p : A≤u) (q : b≤B) (r : c≤C) (o : B≤A) (t : C≤A) (g : limit u b c) :
    0 < (A+B+C)^2-2*(A^2+B^2+C^2) := by
  have high : (A-B-C)^2<4*B*C := by
    have e : A-B-C≤u-b-c := by linarith only [p,q,r]
    rcases le_or_gt 0 (A-B-C) with k|k
    · have w := g.resolve_left (not_lt.mpr (k.trans e))
      linarith only [pow_le_pow_left₀ k e 2,w,mul_le_mul q r pc.le (pos.le.trans q)]
    have v : (-(A-B-C))^2≤B*C := by
      rw [sq]
      exact mul_le_mul (by linarith only [t]) (by linarith only [o])
        (by linarith only [k]) (pos.le.trans q)
    linarith only [v,mul_pos (pos.trans_le q) (pc.trans_le r)]
  linarith only [high]

lemma box_good {z L U : Tri} (b : ∀ i, L i≤z i ∧ z i≤U i) (q : guarded L U) : good z := by
  obtain ⟨p,g0,g1,g2⟩ := q
  constructor
  · exact Finset.sum_pos (fun i _ => (p i).trans_le (b i).1) Finset.univ_nonempty
  simp only [Gram18.form,Fin.sum_univ_three]
  rcases le_total (z 1) (z 0) with e|e
  · rcases le_total (z 2) (z 0) with t|t
    · exact largest (p 1) (p 2) (b 0).2 (b 1).1 (b 2).1 e t g0
    linarith only [largest (p 0) (p 1) (b 2).2 (b 0).1 (b 1).1 t (e.trans t) g2]
  rcases le_total (z 2) (z 1) with t|t
  · linarith only [largest (p 0) (p 2) (b 1).2 (b 0).1 (b 2).1 e t g1]
  linarith only [largest (p 0) (p 1) (b 2).2 (b 0).1 (b 1).1 (e.trans t) t g2]

lemma reorder {z : Tri} (σ : Order) (q : good (z ∘ σ)) : good z := by
  unfold good Gram18.form at *
  simp only [Function.comp_apply,Equiv.sum_comp σ z,Equiv.sum_comp σ (fun i => z i^2)] at q
  exact q

lemma rescale {z : Tri} {r : ℝ} (pr : 0<r) (q : good z) :
    good (fun i => r*z i) := by
  constructor
  · rw [←Finset.mul_sum];exact mul_pos pr q.1
  unfold Gram18.form
  simp only [mul_pow,←Finset.mul_sum]
  have h := mul_pos (sq_pos_of_pos pr) q.2
  unfold Gram18.form at h
  linarith only [h]

def confined (z L U : Tri) := ∃ σ : Order, ∀ i, L i≤z (σ i) ∧ z (σ i)≤U i

theorem interval {a h d e t k l : ℝ} {b : Choice} {L U M N : Tri} (pt : 0<t)
    (w : confined (target a h d e t l b) L U)
    (z : confined (fun i => k*source a h d e t i / length2 d e t) M N)
    (g : guarded (fun i => L i-N i) (fun i => U i-M i)) :
    ∃ σ : Order, good (difference a h d e t k (target a h d e t l b ∘ σ)) := by
  obtain ⟨f,hf⟩ := w
  obtain ⟨p,hp⟩ := z
  let Y := target a h d e t l b
  let S := length2 d e t
  have sp : 0<S := by unfold S length2;positivity
  let v : Tri := fun i => Y (f i) - k*source a h d e t (p i)/S
  have m : good v := box_good
    (fun i => ⟨sub_le_sub (hf i).1 (hp i).2,sub_le_sub (hf i).2 (hp i).1⟩) g
  refine ⟨p.symm.trans f,reorder p ?_⟩
  have eq : difference a h d e t k (Y ∘ (p.symm.trans f)) ∘ p = fun i => S*v i := by
    funext i
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,difference,v,
      mul_sub,mul_div_cancel₀ _ sp.ne']
    rfl
  change good (difference a h d e t k (Y ∘ (p.symm.trans f)) ∘ p)
  rw [eq];exact rescale sp m
#print axioms interval
end Five.Lift19
