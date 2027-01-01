import Passage21

/-! A triangle inside a normalized quadrilateral with crossing diagonals.
The diagonal fractions may vary independently on the closed half interval. -/
noncomputable section
namespace Five.Diamond22
open Tetra Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

def contains (K : Set Plane) (X r : ℝ) :=
  (0,0) ∈ K ∧ (1,0) ∈ K ∧ (X,-r) ∈ K ∧ (X,1-r) ∈ K

variable {K : Set Plane} {X r b c A : ℝ}

/-- A section obtained by placing weight b on the horizontal diagonal. -/
lemma section_mem (cv : Convex ℝ K) (inK : contains K X r)
    (cl : 0 ≤ c) (ch : c ≤ b) (al : 0 ≤ A) (ah : A ≤ 1-b) :
    ((1-b)*X+c,-(1-b)*r+A) ∈ K := by
  let w : Fin 4 → ℝ := ![b-c,c,1-b-A,A]
  let v : Fin 4 → Plane := ![(0,0),(1,0),(X,-r),(X,1-r)]
  have good : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr ch
    · exact cl
    · exact sub_nonneg.mpr ah
    · exact al
  have sw : ∑ i, w i = 1 := by
    simp [w,Fin.sum_univ_succ];ring
  have eq : ∑ i, w i • v i = ((1-b)*X+c,-(1-b)*r+A) := by
    ext <;> simp [w,v,Fin.sum_univ_succ] <;> ring
  rw [←eq]
  apply cv.sum_mem good sw
  intro i _
  fin_cases i
  · exact inK.1
  · exact inK.2.1
  · exact inK.2.2.1
  · exact inK.2.2.2

theorem fit_range (cv : Convex ℝ K) (inK : contains K X r)
    (xl : 0 ≤ X) (xh : X ≤ 1/2) (rl : 0 ≤ r) (rh : r ≤ 1/2)
    (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) (one : (A+b-1)*X ≤ (1-r)*c) (two : (A+b-1)*(1-X) ≤ (1-r)*(b-c)) :
    ((1-b)*X,-(1-b)*r) ∈ K ∧
    ((1-b)*X+b,-(1-b)*r) ∈ K ∧
    ((1-b)*X+c,-(1-b)*r+A) ∈ K := by
  have nz := sub_nonneg.mpr bh
  refine ⟨?_,?_,?_⟩
  · simpa only [add_zero] using section_mem cv inK le_rfl bl le_rfl nz
  · simpa only [add_zero] using section_mem cv inK bl le_rfl le_rfl nz
  rcases le_or_gt A (1-b) with h|h
  · exact section_mem cv inK cl ch al h
  have pos : 0 ≤ A+b-1 := by linarith
  have box : X ∈ Set.Icc (0:ℝ) (1/2) ∧ r ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨⟨xl,xh⟩,⟨rl,rh⟩⟩
  have hi : 0 < 1-r := sub_pos.mpr (lt_of_le_of_lt box.2.2 (by norm_num))
  apply Five.triangle cv _ _ _ inK.1 inK.2.1 inK.2.2.2
  · simpa [area] using hi
  · simp only [area];linarith only [pos,mul_nonneg nz hi.le]
  · simp only [area];linarith only [two]
  · simp only [area];linarith only [one]

/-- The same fit with the two diagonal roles interchanged. -/
theorem swap_range (cv : Convex ℝ K) (inK : contains K X r)
    (xl : 0 ≤ X) (xh : X ≤ 1/2) (rl : 0 ≤ r) (rh : r ≤ 1/2)
    (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) (one : (A+b-1)*r ≤ (1-X)*c) (two : (A+b-1)*(1-r) ≤ (1-X)*(b-c)) :
    (b*X,-b*r) ∈ K ∧ (b*X,b-b*r) ∈ K ∧ (b*X+A,c-b*r) ∈ K := by
  let T (z : Plane) : Plane := (z.2+X,z.1-r)
  have g : Convex ℝ (T ⁻¹' K) := by
    intro p hp q hq u v pu pv e
    have h : T (u • p+v • q) = u • T p+v • T q := by
      ext <;> simp [T] <;>
        linarith only [congrArg (fun w => w*X) e, congrArg (fun w => w*r) e]
    change T _ ∈ K
    rw [h]
    exact cv hp hq pu pv e
  have m : contains (T ⁻¹' K) r X := by
    simp only [contains,Set.mem_preimage,T]
    simpa using And.intro inK.2.2.1 (And.intro inK.2.2.2 (And.intro inK.1 inK.2.1))
  have q := fit_range g m rl rh xl xh bl bh cl ch al one two
  simp only [Set.mem_preimage,T] at q
  convert q using 1 <;> ring_nf

/-- The simpler estimates hold simultaneously on the two folded intervals. -/
lemma charges (xl : 0 ≤ X) (xh : X ≤ 1/2) (rh : r ≤ 1/2)
    (cl : 0 ≤ c) (ch : c ≤ b)
    (one : A+b-1 ≤ c) (two : 2*(A+b-1) ≤ b-c) :
    (A+b-1)*X ≤ (1-r)*c ∧ (A+b-1)*(1-X) ≤ (1-r)*(b-c) := by
  constructor
  · rw [mul_comm (1-r)]
    exact mul_le_mul one (by linarith) xl cl
  · have h := mul_le_mul_of_nonneg_right two (show 0 ≤ (1-X)/2 by linarith)
    have k := mul_le_mul_of_nonneg_left (show (1-X)/2 ≤ 1-r by linarith) (sub_nonneg.mpr ch)
    linarith only [h,k]

theorem fit (cv : Convex ℝ K) (inK : contains K X r)
    (xl : 0 ≤ X) (xh : X ≤ 1/2) (rl : 0 ≤ r) (rh : r ≤ 1/2)
    (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) (one : A+b-1 ≤ c) (two : 2*(A+b-1) ≤ b-c) :
    ((1-b)*X,-(1-b)*r) ∈ K ∧
    ((1-b)*X+b,-(1-b)*r) ∈ K ∧
    ((1-b)*X+c,-(1-b)*r+A) ∈ K := by
  obtain ⟨p,q⟩ := charges xl xh rh cl ch one two
  exact fit_range cv inK xl xh rl rh bl bh cl ch al p q

/-- The same fit with the two diagonal roles interchanged. -/
theorem swap (cv : Convex ℝ K) (inK : contains K X r)
    (xl : 0 ≤ X) (xh : X ≤ 1/2) (rl : 0 ≤ r) (rh : r ≤ 1/2)
    (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) (one : A+b-1 ≤ c) (two : 2*(A+b-1) ≤ b-c) :
    (b*X,-b*r) ∈ K ∧ (b*X,b-b*r) ∈ K ∧ (b*X+A,c-b*r) ∈ K := by
  obtain ⟨p,q⟩ := charges rl rh xh cl ch one two
  exact swap_range cv inK xl xh rl rh bl bh cl ch al p q

#print axioms fit_range
#print axioms swap_range
#print axioms fit
#print axioms swap
end Five.Diamond22
