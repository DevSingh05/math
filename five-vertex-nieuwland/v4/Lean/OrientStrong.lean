import WeightBall5
import TightPlaneSwitch
import SwivelGain
import Padding5
noncomputable section
namespace Five.Radial
open Tetra FourVertex Meter Metric Passage5 Radon5
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def rho : ℝ := 4/10^20
def target : ℝ := 1+1/10^56

variable {P : Solid} {c : Space} {r : Data} {i j : Vertex}

lemma transport (f : Motion) (g : WellInside P) :
    WellInside (fun k => f (P k)) := by
  intro w q d pd m
  have eq : hull (fun k => f (P k)) = f '' hull P := by
    change _ = f.toAffineEquiv.toAffineMap '' convexHull ℝ _
    rw [AffineMap.image_convexHull,←Set.range_comp];rfl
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
  exact Set.image_mono (g w q d pd m)

lemma ball (h : WellInside P) : ∃ c : Space, closedBall c (1/10^6) ⊆ hull P :=
  ⟨_,h (fun _ => 1/5) (by norm_num [Vertex]) 1 (by norm_num) (fun _ => le_rfl)⟩

theorem orient (e : Extreme P) (diam : ∀ i j, dist (P i) (P j) ≤ 1)
    (b : WellInside P) (h : Relation P r)
    (ne : i ≠ j) :
    ∃ Q : Solid, number (hull Q) = number (hull P) ∧
      (∀ k, ‖Q k‖ ≤ 1) ∧ (∀ k l, dist (Q k) (Q l) ≤ 1) ∧ WellInside Q ∧ Relation Q r ∧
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

lemma short {m : ℝ} {g : Space} (diam : ∀ i j, dist (P i) (P j) ≤ 1)
    (p : 0 < m) (z : g 2=1) (t : ℝ) (h : closedBall (P i - t • g) m ⊆ hull P) :
    |t| * Real.sqrt (1+(g 0)^2+(g 1)^2) ≤ 1.01 := by
  have k : hull P ⊆ closedBall (P i) 1 := convexHull_min
    (Set.range_subset_iff.mpr (fun j => mem_closedBall.mpr (diam j i))) (convex_closedBall _ _)
  have a := mem_closedBall.mp (k (h (mem_closedBall_self p.le)))
  rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs] at a
  have e : ‖g‖ = Real.sqrt (1+(g 0)^2+(g 1)^2) := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three,z]
    simp only [Real.norm_eq_abs,sq_abs];congr 1;ring
  rw [←e];linarith only [a]
lemma full {m : ℝ} (p : 0<m) (w : closedBall c m ⊆ hull P) : Meter.Full P :=
  ⟨c,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds _ p) w)⟩
end Five.Radial
