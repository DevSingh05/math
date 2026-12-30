import Grid16Metric
/-! The projected pole test applies to all positions of the crossing
point and all positive splits of the pole height simultaneously. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 6100000
set_option maxRecDepth 31000
variable {a h x y u p q v s k z S : ℝ}

def trial : ℝ := 697/692
lemma tpos : 0<trial := by norm_num [trial]
lemma beats : Origin.scale < trial := by
  unfold trial;linarith only [Origin.scale_interval.2]

def test (m f R : ℝ) := trial^2*(f*R+m)^2 ≤ R*m^2

lemma interpolation {l r : ℝ} (lo : l≤S) (hi : S≤r)
    (a : test k z l) (b : test k z r) : test k z S := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|g
  · rw [le_antisymm lo (hi.trans_eq e.symm)] at a;exact a
  unfold test at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr g)
  have c := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have d := mul_nonneg c (sub_pos.mpr g).le
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr lo),
    mul_nonneg d (sq_nonneg (trial*z))]

lemma raise {d M f : ℝ} (k0 : 0<k) (f0 : 0<f) (pd : 0<d)
    (m : k≤M) (kk : f≤z) (c : test k z (d^2)) :
    trial*(f*d^2+M) ≤ d*M := by
  have t := tpos
  have hz := f0.trans_le kk
  have step : trial*(z*d^2+k)≤d*k := by
    apply le_of_sq_le_sq _ (mul_pos pd k0).le
    rw [mul_pow,mul_pow d k]
    exact c
  have le : trial≤d := by
    apply le_of_mul_le_mul_right _ k0
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) t.le).trans step
  linarith only [step,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr m),
    mul_le_mul_of_nonneg_right kk (show 0≤trial*d^2 by positivity)]

theorem fit (m : Cross a h x y u p q v) (k0 : 0<k)
    (f : h*(u+v) ≤ z) (l : k ≤ m2 a h (p-x) (q-y) (u+v))
    (t : test k z (length2 (p-x) (q-y) (u+v))) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  let Q := family a h x y u p q v
  let D := chord x y u p q v
  have pd : 0<D := chord_pos m
  have tr := tpos
  have full : Meter.Full Q := Oblique14.full m.ph m.pu
  have eq : dist (Q 4) (Q 3)=D := length_eq _ _ _ _ _ _ _ _
  obtain ⟨n,g,ax⟩ := axis (eq.symm ▸ pd : 0<dist (Q 4) (Q 3))
  rw [eq] at ax
  obtain ⟨c,w,i,j,L,Z,r⟩ := chart full m.meet g ax
  have high := size_one m i r.first j r.last
  have fit := raise k0 (mul_pos m.ph (add_pos m.pu m.pv)) pd
    (l.trans (metric r ax)) f (by unfold D;rw [sq];exact t)
  apply Five.lower full tr (projected r m.meet ax pd tr ?_)
  rw [determinant m]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pd)
  linarith only [fit,mul_le_mul_of_nonneg_left high
    (show 0 ≤ trial*D^2*L^2 by positivity)]

theorem direct (m : Cross a h x y u p q v)
    (t : test (m2 a h (p-x) (q-y) (u+v)) (h*(u+v)) (length2 (p-x) (q-y) (u+v))) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  have ht := add_pos m.pu m.pv
  exact fit m (lt_max_of_lt_left (by positivity)) le_rfl le_rfl t
#print axioms direct
#print axioms fit
#print axioms interpolation
end Five.Grid16
