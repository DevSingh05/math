import Strip15Fit
/-! Two signs of the moving projection. In a pair of support maxima,
the contribution of the single upper pole can be counted twice only
when the shear terms cancel. The same holds for the lower pole. -/
noncomputable section
namespace Five.Strip15
open Tetra Tetra.Expansion FourVertex Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

variable {a h x y u p q v r m W : ℝ}

structure Strip (h u v y q W : ℝ) : Prop where
  ph : 0<h
  pu : 0<u
  pv : 0<v
  bounds : ∃ l, l ≤ 0 ∧ h ≤ l+W ∧ l ≤ y ∧ y ≤ l+W ∧ l ≤ q ∧ q ≤ l+W

lemma Strip.pos (b : Strip h u v y q W) : 0<W := by
  obtain ⟨l,g,k,_⟩ := b.bounds
  linarith only [g,k,b.ph]

lemma Strip.gap (b : Strip h u v y q W) (i j : Vertex) :
    family a h x y u p q v i 1 - family a h x y u p q v j 1 ≤ W := by
  obtain ⟨l,g,k,f⟩ := b.bounds
  have t (z : Vertex) :
      l ≤ family a h x y u p q v z 1 ∧ family a h x y u p q v z 1 ≤ l+W := by
    fin_cases z <;> norm_num [family] <;> constructor <;> linarith only [g,k,f,b.ph]
  linarith only [t i,t j]

def bill (T r : ℝ) := max (T+r/2) (r+T/2)

lemma bill_right {T : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (t : u+v=T) (r0 : 0≤r) :
    max (2*v) (v+r) + max (2*u) (u+r) ≤ 2*bill T r := by
  have l : T+r/2 ≤ bill T r := le_max_left _ _
  have k : r+T/2 ≤ bill T r := le_max_right _ _
  rcases le_total (2*v) (v+r) with hv|hv <;> rcases le_total (2*u) (u+r) with hu|hu
  all_goals simp only [max_eq_right,max_eq_left,hv,hu]; linarith only [u0,v0,t,r0,l,k]

theorem switch (b : Strip h u v y q W) (s : |m| * W ≤ r) :
    let P := family a h x y u p q v
    ∃ e : ℝ, e^2=1 ∧ ∀ i j : Vertex,
      (P i 2 - m*(e*P i 1)) - (P j 2 - m*(e*P j 1)) ≤ bill (u+v) r := by
  intro P
  have pr : 0≤r := (mul_nonneg (abs_nonneg m) b.pos.le).trans s
  have d (i j : Vertex) : m*(P i 1-P j 1) ≤ r := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply le_trans _ s
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith only [show P j 1-P i 1 ≤ W from b.gap j i],b.gap i j⟩) (abs_nonneg _)
  have z (i : Vertex) : (-u ≤ P i 2 ∧ P i 2 ≤ v) ∧
      (i≠4 → P i 2 ≤ 0) ∧ (i≠3 → 0 ≤ P i 2) := by
    fin_cases i <;> norm_num [P,family] <;> split_ands <;> linarith only [b.pu,b.pv]
  have upper (i k : Vertex) : P i 2 + P k 2 + m*(P k 1-P i 1) ≤ max (2*v) (v+r) := by
    by_cases t : i=k
    · subst k;rw [sub_self,mul_zero,add_zero];exact le_max_of_le_left (by linarith only [z i])
    apply le_max_of_le_right
    rcases ne_or_eq i 4 with h0|h0
    · linarith only [(z i).2.1 h0,(z k).1,d k i]
    have h1 : k≠4 := by intro l;exact t (h0.trans l.symm)
    linarith only [(z k).2.1 h1,(z i).1,d k i]
  have lower (j l : Vertex) : -P j 2 - P l 2 + m*(P j 1-P l 1) ≤ max (2*u) (u+r) := by
    by_cases t : j=l
    · subst l;rw [sub_self (P j 1),mul_zero,add_zero];exact le_max_of_le_left (by linarith only [z j])
    apply le_max_of_le_right
    rcases ne_or_eq j 3 with h0|h0
    · linarith only [(z j).2.2 h0,(z l).1,d j l]
    have h1 : l≠3 := by intro g;exact t (h0.trans g.symm)
    linarith only [(z l).2.2 h1,(z j).1,d j l]
  by_cases g : ∀ i j : Vertex,
      (P i 2 - m*(1*P i 1)) - (P j 2 - m*(1*P j 1)) ≤ bill (u+v) r
  · exact ⟨1,by norm_num,g⟩
  push Not at g
  obtain ⟨i,j,f⟩ := g
  refine ⟨-1,by norm_num,fun k l => ?_⟩
  linarith only [f,upper i k,lower j l,bill_right b.pu.le b.pv.le rfl pr]

#print axioms switch
end Five.Strip15
