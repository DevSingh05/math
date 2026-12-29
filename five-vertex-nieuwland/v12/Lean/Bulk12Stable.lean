import Bulk12Match

/-! The common-row obstruction persists after independent changes in
all eight normalized coordinates of both inputs. -/
noncomputable section
namespace Five.Bulk12Pair
open Tetra FourVertex Tetra.Expansion Cells Box7 Box7.Pack Atlas
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000

def closePair (X : Bool → Cells.E) :=
  ∀ b i, |X b i - grid N (sample b) i| ≤ 0.000002

def strip (X : Bool → Cells.E) :=
  ∃ V : Space, ⟪V,V⟫=1 ∧ ∀ b, ∃ s t e : ℝ, 0.77 ≤ s ∧ e^2=1 ∧
    ∀ i, 0 ≤ s*e*⟪V,geom (X b) i⟫+t ∧ s*e*⟪V,geom (X b) i⟫+t ≤ X b 1

lemma center {X : Bool → Cells.E} (m : closePair X) (b) :
    Cam.region (block b) (X b) := by
  intro i
  have h := abs_le.mp (m b i)
  norm_num [grid,N,block] at h ⊢
  constructor <;> linarith only [h]

lemma change {X : Bool → Cells.E} (m : closePair X) (b)
    {V : Space} (v : ⟪V,V⟫=1) (i) :
    |⟪V,P b i⟫-⟪V,geom (X b) i⟫| ≤ 0.000006 := by
  have control (j) : |V j| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs];rw [Shadow9.dot] at v
    fin_cases j
    · change V 0 ^ 2 ≤ (1:ℝ)^2
      linarith only [v,sq_nonneg (V 0),sq_nonneg (V 1),sq_nonneg (V 2)]
    · change V 1 ^ 2 ≤ (1:ℝ)^2
      linarith only [v,sq_nonneg (V 0),sq_nonneg (V 1),sq_nonneg (V 2)]
    · change V 2 ^ 2 ≤ (1:ℝ)^2
      linarith only [v,sq_nonneg (V 0),sq_nonneg (V 1),sq_nonneg (V 2)]
  have step (j : Fin 3) : |geom (X b) i j-P b i j| ≤ 0.000002 := by
    fin_cases i <;> fin_cases j <;> simp [P,geom,data] <;> first | exact m b _ | norm_num
  have e (j : Fin 3) : |V j*(geom (X b) i j-P b i j)| ≤ 0.000002 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (control j)).trans (step j)
  rw [Shadow9.dot,Shadow9.dot,abs_le]
  constructor <;> linarith only [abs_le.mp (e 0),abs_le.mp (e 1),abs_le.mp (e 2)]

theorem stable {X : Bool → Cells.E} (m : closePair X) :
    (∀ b, Twin11.success (geom (X b))) ∧ ¬ strip X := by
  refine ⟨fun b => covers b _ (center m b),?_⟩
  rintro ⟨V,v,h⟩
  have clip (b i j) : |⟪V,P b i⟫-⟪V,P b j⟫| ≤ 0.02729 := by
    obtain ⟨s,t,e,u,w,f⟩ := h b
    have a : |s*e*(⟪V,geom (X b) i⟫-⟪V,geom (X b) j⟫)| ≤ X b 1 := by
      rw [abs_le]
      constructor <;> linarith only [f i,f j]
    have y : |e| = 1 :=
      (sq_eq_sq₀ (abs_nonneg e) zero_le_one).mp (by rw [sq_abs,w,one_pow])
    rw [abs_mul,abs_mul,y,abs_of_pos (by linarith only [u] : 0<s),mul_one] at a
    have e1 := abs_le.mp (m b 1)
    norm_num [grid,N,sample] at e1
    have a1 : |⟪V,geom (X b) i⟫-⟪V,geom (X b) j⟫| ≤ 0.027278 := by
      linarith only [a,e1,mul_le_mul_of_nonneg_right u
          (abs_nonneg (⟪V,geom (X b) i⟫-⟪V,geom (X b) j⟫))]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a1,abs_le.mp (change m b v i),abs_le.mp (change m b v j)]
  have n : V 0^2 + V 1^2 + V 2^2 = 1 := by
    rw [Shadow9.dot] at v
    linarith only [v]
  apply n.not_lt
  apply radius
  · have r := clip false 1 0
    norm_num [P,Shadow9.dot,geom,grid,N,sample,data] at r
    linarith only [r]
  · have a := abs_le.mp (clip false 3 4)
    have b := abs_le.mp (clip true 3 4)
    norm_num [P,Shadow9.dot,geom,grid,N,sample,data] at a b
    rw [abs_le];constructor <;> linarith only [a,b]
  · have a := abs_le.mp (clip false 2 3)
    have b := abs_le.mp (clip true 2 3)
    have c := abs_le.mp (clip false 2 4)
    have d := abs_le.mp (clip true 2 4)
    norm_num [P,Shadow9.dot,geom,grid,N,sample,data] at a b c d
    rcases le_total 0 (V 1) with e|e <;> rcases le_total 0 (V 2) with f|f <;>
      simp only [abs_of_nonneg,abs_of_nonpos,e,f] <;> linarith only [a,b,c,d,e,f]
#print axioms stable
end Five.Bulk12Pair
