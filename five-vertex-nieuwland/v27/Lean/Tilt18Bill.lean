import Tilt18Box
/-! Give the larger of the two upper supports the cheaper sign. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Real Chord15 Oblique14
open Grid16 (Cell trial length2 tpos)
set_option maxHeartbeats 4700000
set_option maxRecDepth 34000

def bill (m : Data Span) (g L : Span) (c : ℝ) :=
  max (m.M.hi+L.hi*c)
    (max (max m.B.hi m.C.hi+max 0 (L.hi-low g)*c)
         (min m.B.hi m.C.hi+(L.hi+high g)*c))

lemma bound_bill {w c g L : ℝ} {m : Data Span} {j k : Span} {z : Data ℝ}
    (f : Contains m z) (q : z.M-z.B=z.C)
    (jg : j.has g) (kl : k.has L) (l : 0≤L)
    (p : 0≤w) (t : w≤c) :
    ∃ sg : ℝ, sg^2=1 ∧ place z.M z.B (sg*g) w + L*w ≤ bill m j k c := by
  have r := absolute jg
  obtain ⟨s,u,v⟩ : ∃ s : ℝ, s^2=1 ∧ s*g=|g| := by
    rcases le_total 0 g with a|a
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg a,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos a,neg_one_mul]⟩
  have base : z.M + L*w ≤ bill m j k c :=
    le_trans (add_le_add f.m.2 (mul_le_mul kl.2 t p (l.trans kl.2))) (le_max_left _ _)
  have cheap : max m.B.hi m.C.hi+(L-|g|)*w ≤ bill m j k c := by
    have a : L-|g| ≤ max 0 (k.hi-low j) :=
      le_trans (sub_le_sub kl.2 r.1) (le_max_right _ _)
    exact le_trans (add_le_add le_rfl (mul_le_mul a t p (le_max_left _ _)))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have dear : min m.B.hi m.C.hi+(L+|g|)*w ≤ bill m j k c := by
    have a := add_le_add kl.2 r.2
    have q0 := add_nonneg l (abs_nonneg g)
    exact le_trans (add_le_add le_rfl (mul_le_mul a t p (q0.trans a)))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases le_total m.C.hi m.B.hi with e|e
  · rw [max_eq_left e] at cheap
    rw [min_eq_right e] at dear
    refine ⟨s,u,?_⟩
    rw [place,v,←max_add_add_right,←max_add_add_right,max_le_iff,max_le_iff]
    exact ⟨base,by linarith only [f.b.2,cheap],by linarith only [q,f.c.2,dear]⟩
  rw [max_eq_right e] at cheap
  rw [min_eq_left e] at dear
  refine ⟨-s,by rw [neg_sq,u],?_⟩
  rw [place,neg_mul,v,←max_add_add_right,←max_add_add_right,max_le_iff,max_le_iff]
  exact ⟨base,by linarith only [f.b.2,dear],by linarith only [q,f.c.2,cheap]⟩

def pass (m j : Data Span) (L : Span) (b : Cell) (c : ℝ) :=
    0<m.M.lo ∧ 0<j.M.lo ∧ 0<L.lo ∧ 0≤c ∧
    b.area^2*b.high ≤ c^2*j.M.lo ∧
    (trial * bill m j.g L c)^2 ≤ L.lo*b.low*m.M.lo

lemma adequate {d H R L V S g : ℝ} {m j : Data Span} {k : Span} {z : Data ℝ} {b : Cell} {c : ℝ}
    (f : Contains m z) (q : z.M-z.B=z.C) (jg : j.g.has g) (kl : k.has (L^2))
    (d0 : 0<d) (h0 : 0<H) (r0 : 0<R) (l0 : 0<L)
    (v0 : 0<V) (v1 : V≤b.area) (u0 : j.M.lo ≤ H^2) (u1 : z.M=R^2)
    (e0 : S=d^2) (e : b.low ≤ S ∧ S ≤ b.high) (ok : pass m j k b c) :
    ∃ sg : ℝ, sg^2=1 ∧
    trial*(place (R^2) z.B (sg*g) (V*d/H)+L^2*(V*d/H)) ≤ L*d*R := by
  have n := ok.2.2.2
  have t : V*d/H ≤ c := by
    rw [div_le_iff₀ h0]
    apply le_of_sq_le_sq _ (mul_nonneg n.1 h0.le)
    rw [mul_pow,mul_pow]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ v0.le v1 2) (e0.symm.trans_le e.2)
      (sq_nonneg _) (sq_nonneg _)) (n.2.1.trans (mul_le_mul_of_nonneg_left u0 (sq_nonneg c)))
  obtain ⟨s,a,z1⟩ := bound_bill f q jg kl (sq_nonneg L) (by positivity) t
  rw [u1] at z1
  refine ⟨s,a,le_trans (mul_le_mul_of_nonneg_left z1 tpos.le) ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (L*d),mul_pow L]
  have area := mul_le_mul kl.1 (e.1.trans_eq e0) (Cell.low_nonneg b) (sq_nonneg L)
  exact n.2.2.trans (mul_le_mul area (f.m.1.trans_eq u1) ok.1.le (by positivity))
#print axioms adequate
end Five.Tilt18
