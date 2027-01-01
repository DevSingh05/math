import Center23Cost
/-! Quantitative stability, including displaced poles and unequal
heights, for the full certified neighborhood of the proposed minimizer. -/
noncomputable section
namespace Five.Center23
open Tetra FourVertex Real Axis20 Polar Center22
open Nieuwland.Other.LowestNuTriangularBipyramid
open Passage17 (dev)
open Oblique14 (family)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 33000
variable {a h x y u p q v A B r k w : ℝ} {f : Motion}

lemma direct (g : Center22.Budget a h x y u p q v w) :
    Origin.scale + cost a h x y u p q v ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨A,B,r,f,m,z⟩ := chart (x:=x) (y:=y) (u:=u) (p:=p) (q:=q) (v:=v) g.base
  obtain ⟨d,eq,sg,_⟩ := aligned m
  let L := f (r • pt x y (-u))
  let H := f (r • pt p q v)
  have ok (Z : Eight.Coord) (sz : Spin.domain Z)
      (rel : Set.range (Eight.shape theta Z)=Set.range (fun i => f (r • family a h x y u p q v i)))
      (pay : cost a h x y u p q v ≤ Spin.transverse Z/400+|Z 7|/50000) :
      Origin.scale + cost a h x y u p q v ≤ number (hull (family a h x y u p q v)) := by
    have e : number (hull (Eight.shape theta Z))=number (hull (family a h x y u p q v)) := by
      rw [hull,rel];exact Move.rebase f m.pos.ne' _
    exact le_trans (by linarith only [pay]) ((Spin.rate Origin.verified Z sz).trans_eq e)
  rcases lt_or_ge 0 d with pos|neg
  · refine ok _ (Center22.pairs m g eq pos sg) ?_ ?_
    · rw [recover,z]
    apply rate m g eq pos
    · intro i;rw [position m,sg]
      have idg : diag i=1 := by fin_cases i <;>rfl
      simp [idg];ring
    intro i;rw [position m,sg]
    have idg : diag i=1 := by fin_cases i <;>rfl
    simp [idg];ring
  have pn : 0< -d := by nlinarith only [eq,neg]
  have o : f.linearIsometryEquiv vert = (-(-d)/3) • diag := by rw [neg_neg,sg]
  refine ok _ (pair_rev m g (by rw [neg_sq,eq]) pn o) ?_ ?_
  · rw [recover,z]
    ext t
    simp only [Set.mem_range,Fin.exists_fin_succ]
    norm_num
    tauto
  rw [←reverse]
  apply rate m g.reverse (by rw [neg_sq,eq]) pn
  · intro i;rw [position m,sg]
    have idg : diag i=1 := by fin_cases i <;>rfl
    simp [idg];ring
  intro i;rw [position m,sg]
  have idg : diag i=1 := by fin_cases i <;>rfl
  simp [idg];ring

theorem center_gain (b : Base a h) (g : dev x y u p q v ≤ 0.000113)
    (l : 0.8656854≤h) (zone : 0.8657354≤h ∨ |a-0.5|≤0.00047) :
    Origin.scale + cost a h x y u p q v ≤ number (hull (family a h x y u p q v)) := by
  rcases le_total a 0.5 with left|right
  · exact direct (Center22.centered b left g l zone)
  have h1 : Base (1-a) h := ⟨b.right,by rw [sub_sub_cancel];exact b.left,b.floor⟩
  have h2 : dev (1-x) y u (1-p) q v ≤ 0.000113 := by
    simp only [dev,Trial16.deviation,max_le_iff,abs_le] at g ⊢
    split_ands <;>linarith only [g]
  have h3 : 0.8657354≤h ∨ |1-a-0.5|≤0.00047 := by
    rw [show 1-a-0.5= -(a-0.5) by ring,abs_neg]
    exact zone
  have low := direct (Center22.centered h1 (by linarith only [right]) h2 l h3)
  rw [mirror] at low
  let P := family a h x y u p q v
  let σ := Equiv.swap (0:Vertex) 1
  have eq : number (hull (family (1-a) h (1-x) y u (1-p) q v))=number (hull P) := by
    have z := Move.rebase Zone.flipX (by norm_num : (1:ℝ)≠0) (P ∘ σ)
    rw [Meter.reindex] at z
    rw [Center22.flip]
    simpa [P,σ,Function.comp_apply] using z
  exact low.trans_eq eq

theorem stability (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ Center22.radius h) :
    Origin.scale + min (cost a h x y u p q v) (1.00722384-Origin.scale) ≤
      number (hull (family a h x y u p q v)) := by
  by_cases c : 0.8656854≤h ∧ (0.8657354≤h ∨ |a-0.5|≤0.00047)
  · have d := center_gain ⟨l,b,by linarith only [c.1]⟩ (m.trans (roof c.1)) c.1 c.2
    exact le_trans (add_le_add_right (min_le_left _ _) _) d
  have t : h≤0.8657354 := by
    by_contra! j
    exact c ⟨by linarith,.inl j.le⟩
  have s : h≤0.8656854 ∨ 0.00047≤|a-0.5| := by
    by_contra! j
    exact c ⟨j.1.le,.inr j.2.le⟩
  have k := Center22.strip_result l b ph m t s
  linarith only [k,min_le_right (cost a h x y u p q v) (1.00722384-Origin.scale)]
#print axioms direct
#print axioms center_gain
#print axioms stability
end Five.Center23
