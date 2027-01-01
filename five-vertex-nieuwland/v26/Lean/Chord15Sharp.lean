import Chord15Roll
/-! Exact limit of the rectangular allocation for an equilateral triangle.
Both signs, all rotations, all translations and all allocations are free. -/
noncomputable section
namespace Five.Chord15.Roll
open Tetra FourVertex Real
set_option maxHeartbeats 4400000
set_option maxRecDepth 27000

def Fits (D s : ℝ) := ∃ a b t u r : ℝ, a^2+b^2=1 ∧ 0≤r ∧ r≤1 ∧
    interval a b s t r ∧
    (interval b (-a) s u ((1-r)*D) ∨ interval (-b) a s u ((1-r)*D))

theorem optimal {D s : ℝ} (h : 1≤D) (ps : 0≤s) :
    Fits D s ↔ s ≤ D/(R*D+1) := by
  have pd : 0<D := by linarith
  have pr := rpos
  rw [le_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨a,b,t,u,r,k,_,_,f,g⟩
    have j : s*W |b| |a| ≤ (1-r)*D := by
      rcases g with z|z <;> simpa only [abs_neg] using bill ps z
    have m := wide (abs_nonneg a) (abs_nonneg b) (by rw [sq_abs,sq_abs,k])
    linarith only [j,mul_le_mul_of_nonneg_left (bill ps f) pd.le,
      mul_le_mul_of_nonneg_left m (mul_nonneg ps (sub_nonneg.mpr h)),
      mul_le_mul_of_nonneg_left (total k) ps]
  intro b
  have t : s ≤ (1-s*R)*D := by linarith only [b]
  refine ⟨0,1,0,0,s*R,by norm_num,mul_nonneg ps pr.le,?_,?_,Or.inl ?_⟩
  · apply le_of_mul_le_mul_right _ pd
    linarith only [ps,t]
  · norm_num [interval,mul_nonneg ps pr.le]
  norm_num [interval]
  split_ands <;> linarith only [ps,t]

def exampleBody := Pair14.body (1/2) R (1/2) (R/3) (1/2) (R/3) 3.9 3.9

theorem contrast :
    ¬Fits 7.8 Origin.scale ∧ 1.01 ≤ number (hull exampleBody) ∧
    passes (hull exampleBody) Origin.scale := by
  have foot : Pair14.Foot (1/2) R (1/2) (R/3) := by
    unfold Pair14.Foot
    split_ands <;> linarith only [rpos]
  refine ⟨?_,(Pair14.two_tall (by norm_num) (by norm_num)
    (by linarith only [rsq]) rpos foot foot (by norm_num) (by norm_num)).2⟩
  have pos : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  have r : 0.866≤R := by nlinarith only [rsq,rpos]
  rw [optimal (by norm_num) pos.le]
  intro b
  rw [le_div_iff₀ (by have := rpos;positivity)] at b
  linarith only [b,Origin.scale_interval.1,mul_le_mul_of_nonneg_left r pos.le]
#print axioms optimal
#print axioms contrast
end Five.Chord15.Roll
