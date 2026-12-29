import Chord12Thin
noncomputable section
namespace Five.Chord12
open Tetra FourVertex Meter Metric Passage5 Radon5
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {P : Solid} {c : Space} {r : Data} {i j : Vertex}

def Anchored (P : Solid) : Prop :=
  (∃ v, closedBall v (1/934) ⊆ hull P) ∧
  ∀ w : Data, (∑ i,w i)=1 → ∀ d : ℝ, 0<d → (∀ i, 467*d ≤ w i) →
    closedBall (∑ i,w i • P i) d ⊆ hull P

theorem anchored {X Y Z : Data} (m : Standard X Y Z) (p : 0 < Y 2)
    (h : ∃ l, 1/233 ≤ |Z l|) : Anchored (Flat.geom X Y Z) := by
  obtain ⟨l,k⟩ := h
  obtain ⟨e,w,b⟩ := charges m p k
  constructor
  · have z : ∑ i, budget X l i*(1/934) = 1 := by rw [←Finset.sum_mul,e];norm_num
    exact ⟨_,b _ z _ (by norm_num) (fun _ => le_rfl)⟩
  intro a t d pd low
  exact b _ t d pd (fun i => le_trans (mul_le_mul_of_nonneg_right (w i) pd.le) (low i))

lemma transport (f : Motion) (g : Anchored P) :
    Anchored (fun k => f (P k)) := by

  have eq : hull (fun k => f (P k)) = f '' hull P := by
    change _ = f.toAffineEquiv.toAffineMap '' convexHull ℝ _
    rw [AffineMap.image_convexHull,←Set.range_comp];rfl
  refine ⟨?_,?_⟩
  · obtain ⟨c,b⟩ := g.1
    refine ⟨f c,?_⟩
    rw [eq]
    change closedBall (f.toIsometryEquiv _) _ ⊆ _
    rw [←f.toIsometryEquiv.image_closedBall]
    exact Set.image_mono b
  intro w q d pd m
  have loc (x : Space) : f x = f.linearIsometryEquiv x + f 0 := by
    have u : f (x+(0:Space)) = f.linearIsometryEquiv x + f 0 := f.map_vadd (0:Space) x
    rwa [add_zero] at u
  have v : (∑ i, w i • f (P i)) = f (∑ i, w i • P i) := by
    calc
      _ = ∑ i, (f.linearIsometryEquiv (w i • P i)+w i • f 0) := by
          apply Finset.sum_congr rfl
          intro i _;rw [loc (P i),smul_add,map_smul]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_smul,q,one_smul,←map_sum,←loc]
  rw [eq,v]
  change closedBall (f.toIsometryEquiv _) _ ⊆ _
  rw [←f.toIsometryEquiv.image_closedBall]
  exact Set.image_mono (g.2 w q d pd m)

theorem orient (e : Extreme P) (diam : ∀ i j, dist (P i) (P j) ≤ 1)
    (b : Anchored P) (h : Relation P r)
    (ne : i ≠ j) :
    ∃ Q : Solid, number (hull Q) = number (hull P) ∧
      (∀ k, ‖Q k‖ ≤ 1) ∧ (∀ k l, dist (Q k) (Q l) ≤ 1) ∧ Anchored Q ∧ Relation Q r ∧
      ∀ k, k ≠ i → k ≠ j → Q k 2 = 0 := by
  obtain ⟨f,⟨k,hk⟩,p⟩ := turn P (injective e) i j ne
  let Q : Solid := fun i => f (P i)
  have eq : hull Q = f '' hull P := by
    change _ = f.toAffineEquiv.toAffineMap '' convexHull ℝ _
    rw [AffineMap.image_convexHull,←Set.range_comp];rfl
  have d (n : Vertex) : ‖Q n‖ ≤ 1 := by
    have a := f.isometry.dist_eq (P n) (P k)
    rw [hk,dist_zero_right] at a
    exact a.le.trans (diam n k)
  refine ⟨Q,by rw [eq];exact Move.motion _ f,d,?_,transport f b,Thick.motion h f,p⟩
  intro k l; exact (f.isometry.dist_eq _ _).trans_le (diam k l)

#print axioms anchored
#print axioms orient
end Five.Chord12
