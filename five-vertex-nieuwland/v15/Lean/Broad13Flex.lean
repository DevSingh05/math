import Broad13Uniform
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
namespace Five.WidePlus13
open Tetra Metric Real Radon5
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000

lemma fraction {P : Solid} {r : Data} (h : Relation P r) (i : Vertex) :
    |r i| ≤ 1/2 := by
  have left := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |r j|+r j)
    (fun j _ => by linarith only [neg_le_abs (r j)]) (Finset.mem_univ i)
  have right := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |r j|-r j)
    (fun j _ => sub_nonneg.mpr (le_abs_self _)) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib,h.norm,h.mass] at left
  rw [Finset.sum_sub_distrib,h.norm,h.mass] at right
  rcases le_total 0 (r i) with a|a
  · rw [abs_of_nonneg a] at left ⊢;linarith only [left]
  rw [abs_of_nonpos a] at right ⊢;linarith only [right]

theorem adaptive {P : Solid} (h : Broad13.thick P 0.0086) {r : Data} (g : Relation P r) :
    ∃ c, closedBall c (1/468) ⊆ hull P := by
  let base : Data := fun i => (1-|r i|)/4
  refine ⟨∑ i, base i • P i,?_⟩
  intro y hy
  by_contra bad
  obtain ⟨f,t,u,v⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range P)) ((Set.finite_range P).isCompact_convexHull ℝ).isClosed bad
  have host (i) := u _ (subset_convexHull ℝ _ (Set.mem_range_self (f:=P) i))
  have nf : f ≠ 0 := by
    intro eq
    have r := host 0
    rw [eq] at v r
    exact (lt_asymm v r)
  have pos := norm_pos_iff.mpr nf
  let n := (InnerProductSpace.toDual ℝ Space).symm f
  have norm : ‖n‖=‖f‖ := by simp [n]
  have eval (x : Space) : ⟪n,x⟫=f x := by
    change InnerProductSpace.toDual ℝ Space n x=_
    simp [n]
  have unit : ⟪‖f‖⁻¹ • n,‖f‖⁻¹ • n⟫=1 := by
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      norm,inv_mul_cancel₀ pos.ne',one_pow]
  obtain ⟨a,b,e⟩ := h _ unit
  rw [real_inner_smul_left,real_inner_smul_left,eval,eval,←mul_sub,lt_inv_mul_iff₀ pos] at e
  let a0 : ℝ := if 0 ≤ r b then 1/4 else -1/4
  let w : Data := fun i => base i + a0*r i
  have lo (i) : 0 ≤ w i := by
    have l := fraction g i
    unfold w base a0
    split <;> linarith only [l,neg_le_abs (r i),le_abs_self (r i)]
  have enough : 1/4 ≤ w b := by
    unfold w base a0
    split
    next k => rw [abs_of_nonneg k];linarith
    next k => rw [abs_of_neg (lt_of_not_ge k)];linarith
  have sum : ∑ i, w i=1 := by
    simp only [w,base,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,←Finset.mul_sum,g.norm,g.mass]
    norm_num [Vertex]
  have eq : ∑ i,w i • P i=∑ i,base i • P i := by
    simp only [w,add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,g.disp,
      smul_zero,add_zero]
  rw [←eq] at hy
  let d : ℝ := 1/468
  have pd : 0<d := by unfold d;norm_num
  have le : d*‖f‖ ≤ w b*(t-f (P b)) := by
    have q : ‖f‖*0.0086 ≤ t-f (P b) := by linarith only [e,host a]
    have r := mul_le_mul enough q (by positivity) (lo b)
    unfold d;linarith only [r,pos]
  have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => w i*(t-f (P i)))
    (fun i _ => mul_nonneg (lo i) (sub_nonneg.mpr (host i).le))
    (Finset.mem_univ b)
  have g := le.trans m
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum,one_mul] at g
  have s := (f.le_opNorm (y-∑ i,w i • P i)).trans
    (mul_le_mul_of_nonneg_left (show ‖y-∑ i,w i • P i‖ ≤ d from by
      rwa [←dist_eq_norm,←mem_closedBall]) pos.le)
  rw [Real.norm_eq_abs] at s
  have k := (abs_le.mp s).2
  simp only [map_sub,map_sum,map_smul,smul_eq_mul] at k
  linarith only [v,k,g]

def Anchored (P : Solid) : Prop :=
  (∃ v, closedBall v (1/468) ⊆ hull P) ∧
  ∀ w : Data, (∑ i,w i)=1 → ∀ d : ℝ, 0<d → (∀ i, 117*d ≤ w i) →
    closedBall (∑ i,w i • P i) d ⊆ hull P

theorem anchored {P : Solid} (h : Broad13.thick P 0.0086) : Anchored P := by
  obtain ⟨r,m⟩ := find P
  exact ⟨adaptive h m, fun _ a _ p b => Broad13.support_ball h a p b⟩

variable {P : Solid} {c : Space} {r : Data} {i j : Vertex}
open FourVertex Meter Passage5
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
end Five.WidePlus13
