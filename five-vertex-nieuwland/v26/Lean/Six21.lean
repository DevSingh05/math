import Support21
/-! Six boundary cases suffice for any fixed moving frame and the
same three host supporting directions, allowing a fresh translation
for each configuration. The endpoints here include degenerate shapes. -/
noncomputable section
namespace Five.Support21
open Tetra FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {A B D F G H R : Space} {r C K : ℝ} {P : Solid}

def ends (A B D F G H : Space) (C : ℝ) :=
  ∀ R ∈ ({0,A,B}:Set Space), ∀ r : ℝ, r=0 ∨ r=1 →
    supports (cloud A B D R r) F G H C

lemma attained (A B F : Space) :
    ∃ R ∈ ({0,A,B}:Set Space), peak A B F = ⟪F,R⟫ := by
  unfold peak
  rcases le_total (max ⟪F,A⟫ ⟪F,B⟫) 0 with n|n
  · exact ⟨0,by simp,by rw [max_eq_left n,inner_zero_right]⟩
  rw [max_eq_right n]
  rcases le_total ⟪F,A⟫ ⟪F,B⟫ with g|g
  · exact ⟨B,by simp,max_eq_right g⟩
  exact ⟨A,by simp,max_eq_left g⟩

lemma floor (f : ∀ i, ⟪F,cloud A B D R r i⟫ ≤ K) : peak A B F≤K := by
  have h : ⟪F,(0:Space)⟫ ≤ K := f 0
  rw [inner_zero_right] at h
  exact max_le h (max_le (f 1) (f 2))

lemma rotate (m : ends A B D F G H C) : ends A B D G H F C := by
  intro R h r z
  obtain ⟨l,j,k,b,w⟩ := m R h r z
  exact ⟨j,k,l,by linarith only [b],fun i => ⟨(w i).2.1,(w i).2.2,(w i).1⟩⟩

lemma necessary (m : ends A B D F G H C) :
    peak A B F+peak A B G+peak A B H+|⟪F,D⟫|≤C := by
  obtain ⟨R,n,e⟩ := attained A B F
  rw [e]
  rcases le_total 0 ⟪F,D⟫ with z|z
  · rw [abs_of_nonneg z]
    obtain ⟨l,j,k,b,w⟩ := m R n 0 (Or.inl rfl)
    have p : ⟪F,R+(1-(0:ℝ)) • D⟫ ≤ l := (w 4).1
    rw [sub_zero,one_smul,inner_add_right] at p
    linarith only [p,b,floor (fun i => (w i).2.1),floor (fun i => (w i).2.2)]
  rw [abs_of_nonpos z]
  obtain ⟨l,j,k,b,w⟩ := m R n 1 (Or.inr rfl)
  have p : ⟪F,R-(1:ℝ) • D⟫ ≤ l := (w 3).1
  rw [one_smul,inner_sub_right] at p
  linarith only [p,b,floor (fun i => (w i).2.1),floor (fun i => (w i).2.2)]

theorem bound (m : ends A B D F G H C) : cost A B D F G H≤C := by
  simp only [cost,drift,add_max,max_le_iff]
  split_ands <;> linarith only [necessary m,necessary (rotate m),necessary (rotate (rotate m))]

theorem exact_cost (balance : F+G+H=0) :
    universal A B D F G H C ↔ cost A B D F G H≤C := by
  refine ⟨fun m => bound ?_,sufficient balance⟩
  rintro R mem r (rfl|rfl)
  · exact m R (subset_convexHull ℝ _ mem) 0 le_rfl zero_le_one
  exact m R (subset_convexHull ℝ _ mem) 1 zero_le_one le_rfl

theorem six (balance : F+G+H=0) :
    universal A B D F G H C ↔ ends A B D F G H C := by
  rw [exact_cost balance]
  refine ⟨?_,bound⟩
  rintro h R mem r (rfl|rfl)
  · exact sufficient balance h R (subset_convexHull ℝ _ mem) 0 le_rfl zero_le_one
  exact sufficient balance h R (subset_convexHull ℝ _ mem) 1 zero_le_one le_rfl
#print axioms six
#print axioms exact_cost
end Five.Support21
