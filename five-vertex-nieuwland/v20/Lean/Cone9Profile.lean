import Cone9Table
import Cone9Projection

/-! Explicit perturbation radii over the entire positive height axis.
The middle interval includes the candidate and uses the balanced local
estimate. Outside it the projection bounds are all strict at the target. -/
noncomputable section
namespace Five.Cone9
open Cells Box7 Tetra FourVertex Real Arcs
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 4700000
set_option maxRecDepth 28000

/-- A share of the inscribed ball guaranteed by moving optimizers. -/
def share (t : ℝ) : ℝ :=
  if t ≤ 0.8 then 0.005 else
  if t ≤ 1.2 then 0.0013 else
  if t ≤ 1.35 then 0.0006 else
  if t ≤ 1.45 then 0.00018 else
  if t ≤ 1.50 then 0.000065 else
  if t ≤ 1.55 then 0.000015 else
  if t ≤ 1.57 then 0.0000035 else
  if t ≤ 1.578 then 0.00000075 else
  if t ≤ 1.58023 then 0.000000085 else
  if t ≤ 1.585 then 0.0000079 else
  if t ≤ 1.595 then 0.00011 else
  if t ≤ 1.8 then 0.00027 else
  if t ≤ 1.9 then 0.001 else
  if t ≤ 2.2 then 0.005 else
  if t ≤ 4 then 0.0125 else
  if t ≤ 10 then 0.015 else
  0.00038

def core (t : ℝ) := 1.58023 ≤ t ∧ t ≤ 1.58085
instance (t : ℝ) : Decidable (core t) := by unfold core;infer_instance

def width (t : ℝ) : ℝ :=
  if core t then 0.0000029 else share t * radius t

theorem minimum (t : ℝ) : 0.000000085 * radius t ≤ width t := by
  unfold width
  split
  · have k : 1 ≤ √(1+2*t^2) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [sq_nonneg t]
    have v : radius t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [k])
    linarith only [v]
  · apply mul_le_mul_of_nonneg_right _ (rad_pos t).le
    unfold share
    by_cases k0 : t ≤ 0.8
    · rw [ite_eq_left k0];norm_num
    rw [ite_eq_right k0]
    by_cases k1 : t ≤ 1.2
    · rw [ite_eq_left k1];norm_num
    rw [ite_eq_right k1]
    by_cases k2 : t ≤ 1.35
    · rw [ite_eq_left k2];norm_num
    rw [ite_eq_right k2]
    by_cases k3 : t ≤ 1.45
    · rw [ite_eq_left k3];norm_num
    rw [ite_eq_right k3]
    by_cases k4 : t ≤ 1.50
    · rw [ite_eq_left k4];norm_num
    rw [ite_eq_right k4]
    by_cases k5 : t ≤ 1.55
    · rw [ite_eq_left k5];norm_num
    rw [ite_eq_right k5]
    by_cases k6 : t ≤ 1.57
    · rw [ite_eq_left k6];norm_num
    rw [ite_eq_right k6]
    by_cases k7 : t ≤ 1.578
    · rw [ite_eq_left k7];norm_num
    rw [ite_eq_right k7]
    by_cases k8 : t ≤ 1.58023
    · rw [ite_eq_left k8]
    rw [ite_eq_right k8]
    by_cases k9 : t ≤ 1.585
    · rw [ite_eq_left k9];norm_num
    rw [ite_eq_right k9]
    by_cases k10 : t ≤ 1.595
    · rw [ite_eq_left k10];norm_num
    rw [ite_eq_right k10]
    by_cases k11 : t ≤ 1.8
    · rw [ite_eq_left k11];norm_num
    rw [ite_eq_right k11]
    by_cases k12 : t ≤ 1.9
    · rw [ite_eq_left k12];norm_num
    rw [ite_eq_right k12]
    by_cases k13 : t ≤ 2.2
    · rw [ite_eq_left k13];norm_num
    rw [ite_eq_right k13]
    by_cases k14 : t ≤ 4
    · rw [ite_eq_left k14];norm_num
    rw [ite_eq_right k14]
    by_cases k15 : t ≤ 10
    · rw [ite_eq_left k15];norm_num
    rw [ite_eq_right k15]
    norm_num

theorem width_pos (t : ℝ) : 0 < width t :=
  lt_of_lt_of_le (mul_pos (by norm_num) (rad_pos t)) (minimum t)

theorem middle {t : ℝ} (h : core t) {P : Solid}
    (d : dist P (center t) ≤ 0.0000029) : rigid P := by
  obtain ⟨l,u⟩ := h
  have pt : 0 < t := by linarith
  have p : theta ≠ 0 := by linarith only [Origin.verified.height.1]
  have a : |theta/t-1| ≤ 0.0002 := by
    rw [abs_le]
    constructor
    · apply le_sub_iff_add_le.mpr
      rw [le_div_iff₀ pt]
      linarith only [u,Origin.verified.height.1]
    · apply sub_le_iff_le_add.mpr
      rw [div_le_iff₀ pt]
      linarith only [l,Origin.verified.height.2]
  apply RadialTube.thick a
  rw [RadialTube.center,Trap.radius,
    show (1+(theta/t-1))*(1/(√2*theta)) = 1/(√2*t) by field_simp;ring]
  exact d

theorem away {t : ℝ} (p : 0 < t) (gap : t ≤ 1.58023 ∨ 1.58085 ≤ t)
    {P : Solid} (d : dist P (center t) < share t * radius t) : Strong P := by
  unfold share at d
  by_cases h0 : t ≤ 0.8
  · rw [ite_eq_left h0] at d
    exact slab p (g:=0.005) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice0
      (by norm_num [Axial.D];linarith only [p]) (by norm_num [Axial.D];linarith only [h0]) d
  rw [ite_eq_right h0] at d
  by_cases h1 : t ≤ 1.2
  · rw [ite_eq_left h1] at d
    exact slab p (g:=0.0013) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice1
      (by norm_num [Axial.D];linarith only [h0]) (by norm_num [Axial.D];linarith only [h1]) d
  rw [ite_eq_right h1] at d
  by_cases h2 : t ≤ 1.35
  · rw [ite_eq_left h2] at d
    exact slab p (g:=0.0006) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice2
      (by norm_num [Axial.D];linarith only [h1]) (by norm_num [Axial.D];linarith only [h2]) d
  rw [ite_eq_right h2] at d
  by_cases h3 : t ≤ 1.45
  · rw [ite_eq_left h3] at d
    exact slab p (g:=0.00018) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice3
      (by norm_num [Axial.D];linarith only [h2]) (by norm_num [Axial.D];linarith only [h3]) d
  rw [ite_eq_right h3] at d
  by_cases h4 : t ≤ 1.50
  · rw [ite_eq_left h4] at d
    exact slab p (g:=0.000065) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice4
      (by norm_num [Axial.D];linarith only [h3]) (by norm_num [Axial.D];linarith only [h4]) d
  rw [ite_eq_right h4] at d
  by_cases h5 : t ≤ 1.55
  · rw [ite_eq_left h5] at d
    exact slab p (g:=0.000015) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice5
      (by norm_num [Axial.D];linarith only [h4]) (by norm_num [Axial.D];linarith only [h5]) d
  rw [ite_eq_right h5] at d
  by_cases h6 : t ≤ 1.57
  · rw [ite_eq_left h6] at d
    exact slab p (g:=0.0000035) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice6
      (by norm_num [Axial.D];linarith only [h5]) (by norm_num [Axial.D];linarith only [h6]) d
  rw [ite_eq_right h6] at d
  by_cases h7 : t ≤ 1.578
  · rw [ite_eq_left h7] at d
    exact slab p (g:=0.00000075) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice7
      (by norm_num [Axial.D];linarith only [h6]) (by norm_num [Axial.D];linarith only [h7]) d
  rw [ite_eq_right h7] at d
  by_cases h8 : t ≤ 1.58023
  · rw [ite_eq_left h8] at d
    exact slab p (g:=0.000000085) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice8
      (by norm_num [Axial.D];linarith only [h7]) (by norm_num [Axial.D];linarith only [h8]) d
  rw [ite_eq_right h8] at d
  by_cases h9 : t ≤ 1.585
  · rw [ite_eq_left h9] at d
    have g := gap.resolve_left h8
    exact slab p (g:=0.0000079) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice9
      (by norm_num [Axial.D];linarith only [g]) (by norm_num [Axial.D];linarith only [h9]) d
  rw [ite_eq_right h9] at d
  by_cases h10 : t ≤ 1.595
  · rw [ite_eq_left h10] at d
    exact slab p (g:=0.00011) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice10
      (by norm_num [Axial.D];linarith only [h9]) (by norm_num [Axial.D];linarith only [h10]) d
  rw [ite_eq_right h10] at d
  by_cases h11 : t ≤ 1.8
  · rw [ite_eq_left h11] at d
    exact slab p (g:=0.00027) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice11
      (by norm_num [Axial.D];linarith only [h10]) (by norm_num [Axial.D];linarith only [h11]) d
  rw [ite_eq_right h11] at d
  by_cases h12 : t ≤ 1.9
  · rw [ite_eq_left h12] at d
    exact slab p (g:=0.001) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice12
      (by norm_num [Axial.D];linarith only [h11]) (by norm_num [Axial.D];linarith only [h12]) d
  rw [ite_eq_right h12] at d
  by_cases h13 : t ≤ 2.2
  · rw [ite_eq_left h13] at d
    exact slab p (g:=0.005) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice13
      (by norm_num [Axial.D];linarith only [h12]) (by norm_num [Axial.D];linarith only [h13]) d
  rw [ite_eq_right h13] at d
  by_cases h14 : t ≤ 4
  · rw [ite_eq_left h14] at d
    exact slab p (g:=0.0125) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice14
      (by norm_num [Axial.D];linarith only [h13]) (by norm_num [Axial.D];linarith only [h14]) d
  rw [ite_eq_right h14] at d
  by_cases h15 : t ≤ 10
  · rw [ite_eq_left h15] at d
    exact slab p (g:=0.015) (by norm_num) (by norm_num) (by norm_num [Axial.D]) slice15
      (by norm_num [Axial.D];linarith only [h14]) (by norm_num [Axial.D];linarith only [h15]) d
  rw [ite_eq_right h15] at d

  exact perturb p (by norm_num : (0:ℝ)<0.00038) (by norm_num) (by norm_num)
    (Axial.tail t (by linarith only [h15])) d

/-- The local lower bound with equality only up to similarity, for
an explicit nonzero neighborhood of every centered bipyramid. -/
theorem all_heights {t : ℝ} (p : 0 < t) {P : Solid}
    (d : dist P (center t) < width t) : rigid P := by
  unfold width at d
  split at d
  · rename_i h
    exact middle h d.le
  · rename_i h
    exact (away p (by unfold core at h; push Not at h;by_cases e : t ≤ 1.58023
                      · exact Or.inl e
                      · exact Or.inr (h (le_of_not_ge e)).le) d).rigid

theorem unconditional {t : ℝ} (p : 0 < t) {P : Solid}
    (d : dist P (center t) ≤ 0.000000084 * radius t) :
    Origin.scale ≤ number (hull P) ∧ (¬Passage5.SameShape P → Origin.scale < number (hull P)) := by
  have e := (d.trans_lt (mul_lt_mul_of_pos_right (by norm_num : (0.000000084:ℝ)<0.000000085)
    (rad_pos t))).trans_le (minimum t)
  obtain ⟨a,b⟩ := all_heights p e
  exact ⟨a,fun ne => lt_of_not_ge (fun k => ne (b k))⟩

#print axioms away
#print axioms all_heights
#print axioms unconditional
end Five.Cone9
