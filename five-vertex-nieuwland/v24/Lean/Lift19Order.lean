import Lift19Box
/-! Sorting is optimal also for an arbitrary lifted triangle. The
enclosure permits independent reordering at different points of a cell. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Gram18 (Tri Order good)
open Grid16 (length2 trial tpos)
set_option maxHeartbeats 5600000
set_option maxRecDepth 37000
variable {a h d e t x y u p q v k s : ℝ}

lemma trace (V W : Tri) (r : ℝ) (σ : Order) :
    (∑ i,(r*W (σ i)-V i)) = r*(∑ i,W i) - (∑ i,V i) := by
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Equiv.sum_comp σ W]

lemma norma (V W : Tri) (r : ℝ) (σ : Order) :
    (∑ i,(r*W (σ i)-V i)^2) = r^2*(∑ i,W i^2) + (∑ i,V i^2) -
      2*r*(∑ i,V i*W (σ i)) := by
  have h (i) : (r*W (σ i)-V i)^2=r^2*W (σ i)^2+V i^2-2*r*(V i*W (σ i)) := by ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Equiv.sum_comp σ (fun i => W i^2)]

lemma best {V W : Tri} {r : ℝ} (pr : 0≤r) {σ τ : Order}
    (sorted : Monovary V (W ∘ σ)) (g : good (fun i => r*W (τ i)-V i)) :
    good (fun i => r*W (σ i)-V i) := by
  have q : (∑ i,V i*W (τ i)) ≤ ∑ i,V i*W (σ i) := by
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using
      (sorted.sum_mul_comp_perm_le_sum_mul (σ:=τ.trans σ.symm))
  unfold good Gram18.form at g ⊢
  dsimp only at g ⊢
  rw [trace,norma] at g ⊢
  refine ⟨g.1,?_⟩
  linarith only [g.2,mul_le_mul_of_nonneg_left q pr]

theorem sorted_test {Y : Tri} {σ : Order}
    (sorted : Monovary (fun i => k*source a h d e t i) (Y ∘ σ)) :
    (∃ τ : Order, good (difference a h d e t k (Y ∘ τ))) ↔
    good (difference a h d e t k (Y ∘ σ)) := by
  refine ⟨?_,fun g => ⟨σ,g⟩⟩
  rintro ⟨τ,g⟩
  exact best (τ:=τ) (show 0≤length2 d e t by unfold length2;positivity) sorted g

def test_box (a h d e t : ℝ) :=
  ∃ (l : ℝ) (b : Choice) (Y Z U V : Tri), 0≤l ∧ l≤1 ∧
    confined (target a h d e t l b) Y Z ∧
    confined (fun i => trial^2 * source a h d e t i / length2 d e t) U V ∧
    guarded (fun i => Y i-V i) (fun i => Z i-U i)

theorem from_intervals (pt : 0<t) (g : test_box a h d e t) : wins a h d e t := by
  obtain ⟨l,b,Y,Z,U,V,p,s,hf,hg,c⟩ := g
  obtain ⟨σ,u⟩ := interval pt hf hg c
  exact ⟨l,p,s,b,σ,u⟩

theorem obstructed (m : Cross a h x y u p q v) (k : Add18.Region a h x y u p q v) :
    ¬ possible a h x y u p q v Origin.scale ∧ ¬wins a h (p-x) (q-y) (u+v) ∧
      1.007224 ≤ number (hull (family a h x y u p q v)) := by
  let P := family a h x y u p q v
  have fail (s : ℝ) (ps : 1.007≤s) : ¬opens P s := by
    rintro ⟨r,u,v,p,h,c1,c2⟩
    have w := Add18.separated k (ps.trans p.le) h
    change 0.05^2 < Add18.sq u v (P 4-P 3) at w
    rw [Add18.sq,c1,c2] at w
    norm_num at w
  have small : 1.007≤Origin.scale := by linarith only [Origin.scale_interval.1]
  have pos := (show (0:ℝ)<1.007 by norm_num).trans_le small
  exact ⟨fun e => fail _ small ((criterion m pos).mpr e),
    fun e => fail _ (small.trans Grid16.beats.le) (placement m e),(Add18.contrast k).1⟩
#print axioms sorted_test
#print axioms from_intervals
#print axioms obstructed
end Five.Lift19
