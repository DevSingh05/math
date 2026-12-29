import Region10Data
noncomputable section
namespace Five.Strip10.Data
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000

variable (d : Data)

lemma fit {c e : Space} {m t : ℝ} (g : Ortho2 c e)
    (wide : ∀ i, 0 ≤ ⟪c,d.P i⟫ + d.b ∧ ⟪c,d.P i⟫ + d.b ≤ m)
    (high : ∀ i, 0 ≤ ⟪e,d.P i⟫ + t ∧ s * (⟪e,d.P i⟫ + t) ≤ (1-s*m)*d.H) :
    Witness d.P s := by
  let a := 1-s*m
  refine ⟨axis,A d.u d.v,c,e,(a*d.x+s*d.b,s*t),d.host,g,?_⟩
  intro i
  have eq : s • shot c e (d.P i)+(a*d.x+s*d.b,s*t) =
      (a*d.x+s*(⟪c,d.P i⟫+d.b),s*(⟪e,d.P i⟫+t)) := by
    ext <;> simp [shot] <;> ring
  rw [eq]
  have ps : 0 < s := by norm_num [s]
  exact d.box (mul_nonneg ps.le (wide i).1)
    (by unfold a;linarith only [mul_le_mul_of_nonneg_left (wide i).2 ps.le])
    (mul_nonneg ps.le (high i).1) (high i).2

lemma room (lo : 2.18*d.b ≤ d.H) (up : d.H ≤ 0.94) :
    s*(2*d.b) ≤ (1-s*(d.H+d.b))*d.H := by
  have w := mul_le_mul_of_nonneg_right d.thin d.pos.le
  unfold s
  rcases le_total d.H 0.04 with h|h
  · linarith only [w,lo,d.pos,mul_le_mul_of_nonneg_right h d.pos.le]
  · linarith only [w,h,up,d.thin,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr up)]

theorem middle (lo : 2.18*d.b ≤ d.H) (up : d.H ≤ 0.94) : Witness d.P s := by
  apply d.fit (m:=d.H+d.b) (t:=d.b) d.plug
  · intro i
    by_cases h : i=4
    · rw [h,d.forward]
      exact ⟨by linarith only [d.pos,d.pb],le_rfl⟩
    have v := abs_le.mp (d.horizontal h).1
    constructor <;> linarith only [v,lo,d.pb]
  intro i
  have w : |⟪C d.u d.v,d.P i⟫| ≤ d.b := by
    by_cases h : i=4
    · rw [h,d.normal,abs_zero];exact d.pb.le
    exact (d.horizontal h).2
  exact ⟨by linarith only [abs_le.mp w],
    (mul_le_mul_of_nonneg_left (by linarith only [abs_le.mp w] :
      ⟪C d.u d.v,d.P i⟫+d.b ≤ 2*d.b) (by norm_num [s] : 0 ≤ s)).trans (d.room lo up)⟩

theorem very (lo : 0.94 ≤ d.H) : Witness d.P s := by
  let q := if d.x ≤ 1/2 then (15/17:ℝ) else -(15/17)
  let v := if d.x ≤ 1/2 then (0:ℝ) else 15/17
  have sq : q^2=(15/17:ℝ)^2 := by unfold q;split_ifs <;> ring
  have shift (x : ℝ) (hx : 0 ≤ x) (ux : x ≤ 1) : 0 ≤ q*x+v ∧ q*x+v ≤ 15/17 := by
    unfold q v
    split_ifs <;> constructor <;> linarith only [hx,ux]
  have hi : q*d.x+v ≤ 15/34 := by unfold q v;split_ifs <;> linarith
  have bh := mul_le_mul_of_nonneg_right d.thin d.pos.le
  apply d.fit (m:=2*d.b) (t:=v+8/17*d.b) (d.tall sq)
  · intro i
    by_cases e : i=4
    · rw [e,d.normal];constructor <;> linarith only [d.pb]
    have b := abs_le.mp (d.horizontal e).2
    constructor <;> linarith only [b]
  intro i
  rw [d.decomp]
  unfold s
  by_cases e : i=4
  · rw [e,d.forward,d.tip]
    change 0 ≤ q*d.x + _ + _ ∧ 1.01 * (q*d.x + _ + _) ≤ _
    have w := shift d.x d.px d.ux
    constructor <;> linarith only [bh,lo,d.thin,hi,d.pb,w]
  have w := shift (d.P i 0) (d.foot i e).1.1 (d.foot i e).1.2
  have b := abs_le.mp (d.horizontal e).1
  constructor <;> linarith only [bh,lo,d.thin,d.pb,w,b]

theorem away (lo : 2.18*d.b ≤ d.H) : Witness d.P s := by
  rcases le_total d.H 0.94 with h|h
  · exact d.middle lo h
  · exact d.very h

#print axioms middle
#print axioms very
#print axioms away
end Five.Strip10.Data
