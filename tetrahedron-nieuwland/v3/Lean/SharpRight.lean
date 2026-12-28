import RightTable
import RightCenter

/-! The right-hand neighborhood of the optimal tetrahedron.
A single affine secant bound covers both edge orderings. -/
noncomputable section
namespace SharpRight
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace Secant

theorem inBox {a b c d e g : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 0.01) (hb : 0 ≤ b ∧ b ≤ 0.01)
    (hc : 0 ≤ c ∧ c ≤ 0.01) (hd : 0 ≤ d ∧ d ≤ 0.01)
    (he : 0 ≤ e ∧ e ≤ 0.01) (hg : 0 ≤ g ∧ g ≤ 0.01) :
    Vec.box.bind ⟨a,b,c,d,e,g⟩ := by
  have aux {x : ℝ} (h : 0 ≤ x ∧ x ≤ 0.01) : I.mem ⟨0,1000000⟩ x := by
    constructor <;> norm_num [val,D] <;> linarith
  exact ⟨aux ha,aux hb,aux hc,aux hd,aux he,aux hg⟩

private theorem grow {w m : Vec ℝ} (hw : Vec.box.bind w) (hm : scoreBounds.ds.bind m)
    (cmp : w.g ≤ w.b) :
    0.003*(w.a+w.b+w.c+w.d+w.e+w.g) ≤ w.dot m := by
  obtain ⟨a,b,c,d,e,g⟩ := hm
  obtain ⟨A,B,C,D',E,G⟩ := hw
  have base {y : ℝ} (h : I.mem ⟨0,1000000⟩ y) : 0 ≤ y := by
    simpa [val] using h.1
  have p := mul_le_mul_of_nonneg_left a.1 (base A)
  have q := mul_le_mul_of_nonneg_left b.1 (base B)
  have r := mul_le_mul_of_nonneg_left c.1 (base C)
  have s := mul_le_mul_of_nonneg_left d.1 (base D')
  have t := mul_le_mul_of_nonneg_left e.1 (base E)
  have u := mul_le_mul_of_nonneg_left g.1 (base G)
  norm_num [scoreBounds,val,D] at p q r s t u
  unfold Vec.dot
  linarith only [p,q,r,s,t,u,base A,base B,base C,base D',base E,base G,cmp]

def mass (w : Vec ℝ) : ℝ := w.a+w.b+w.c+w.d+w.e+w.g

theorem family_good {M : ℝ} {w : Vec ℝ} {strict : Prop}
    (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073) (root : M*(4-M)^2 = 4)
    (hw : Vec.box.bind w) (cmp : w.g ≤ w.b) (pos : strict → 0 < mass w) :
    Good (scale M w.a) (family M w) strict := by
  obtain ⟨win,core⟩ := estimates lo hi w hw
  have cen : residual (family M (Vec.same 0)) (scale M 0) = 0 := by
    have z : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.01 := by norm_num
    have h : Vec.box.bind (Vec.same 0) := inBox z z z z z z
    have je := (estimates lo hi _ h).1.J
    rw [residual_eq _ je]
    have reduce : family M (Vec.same 0) = ⟨1,1,1,M,M,M,1,M⟩ := by
      simp [family,Vec.same]
    rw [reduce]
    exact mul_eq_zero_of_left (center_zero lo hi root) _
  obtain ⟨m,hm,eq⟩ := core.slope
  have lower : 0.003 * mass w ≤ residual (family M w) (scale M w.a) := by
    rw [eq,cen,zero_add]
    exact grow hw hm cmp
  have m0 : 0 ≤ mass w := by
    obtain ⟨a,b,c,d,e,g⟩ := hw
    have base {y : ℝ} (h : I.mem ⟨0,1000000⟩ y) : 0 ≤ y := by
      simpa [val] using h.1
    unfold mass
    linarith only [base a,base b,base c,base d,base e,base g]
  exact win.good ((mul_nonneg (by norm_num) m0).trans lower)
    (fun p => (mul_pos (by norm_num) (pos p)).trans_le lower)

end Secant
open Secant

/-- The longest spoke meets the shortest base edge. -/
theorem caseA {M a b c d e : ℝ}
    (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073) (root : M*(4-M)^2 = 4)
    (ha : 0 ≤ a ∧ a ≤ 0.01) (hb : 0 ≤ b ∧ b ≤ 0.01)
    (hc : 0 ≤ c ∧ c ≤ 0.01) (hd : 0 ≤ d ∧ d ≤ 0.01)
    (he : 0 ≤ e ∧ e ≤ 0.01) :
    Good (scale M a) ⟨1-b,1-c,1,M-a+e,M-a,M-a+d,1-c,M-a+d⟩
      (0 < a+b+c+d+e) := by
  have z : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.01 := by norm_num
  have h := family_good (strict := 0 < a+b+c+d+e) lo hi root
    (inBox ha hb hc hd he z) hb.1 (by simp [mass])
  simpa [family] using h

/-- The longest spoke is opposite the shortest base edge.
Use the ordering in which the shorter adjacent spoke comes first. -/
theorem caseB {M a b c d e : ℝ}
    (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073) (root : M*(4-M)^2 = 4)
    (ha : 0 ≤ a ∧ a ≤ 0.01) (hb : 0 ≤ b ∧ b ≤ 0.01)
    (hc : 0 ≤ c ∧ c ≤ 0.01) (hd : 0 ≤ d ∧ d ≤ 0.01)
    (he : 0 ≤ e ∧ e ≤ 0.01) :
    Good (scale M a) ⟨1-c,1,1-b,M-a+e,M-a,M-a+d,1-b,M-a+d⟩ (0 < a+b+c+d+e) ∨
    Good (scale M a) ⟨1-b,1,1-c,M-a+d,M-a,M-a+e,1-c,M-a+e⟩ (0 < a+b+c+d+e) := by
  have z : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.01 := by norm_num
  rcases le_total b c with bc|cb
  · left
    have h := family_good (strict := 0 < a+b+c+d+e) lo hi root
      (inBox ha hc z hd he hb) bc (by intro hpos; simp only [mass]; linarith only [hpos])
    simpa [family] using h
  · right
    have h := family_good (strict := 0 < a+b+c+d+e) lo hi root
      (inBox ha hb z he hd hc) cb (by intro hpos; simp only [mass]; linarith only [hpos])
    simpa [family] using h

#print axioms caseA
#print axioms caseB
end SharpRight
