import Diamond22

/-! The corner diamond and the limiting triangle already enforce both
inequalities of the normalized target test. All translations are free. -/
noncomputable section
namespace Five.Sharp22
open Tetra Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

def corners (X r : ℝ) : Set Plane :=
  {(0,0), (1,0), (X,-r), (X,1-r)}

def region (X r : ℝ) := convexHull ℝ (corners X r)

/-- A translate of the prescribed triangle lies in the normalized hull. -/
def fits (b c A X r : ℝ) : Prop :=
  ∃ u v : ℝ, (u,v) ∈ region X r ∧ (u+b,v) ∈ region X r ∧
    (u+c,v+A) ∈ region X r

def allFits (b c A : ℝ) : Prop :=
  ∀ X r : ℝ, 0 ≤ X → X ≤ 1/2 → 0 ≤ r → r ≤ 1/2 → fits b c A X r

def ends (b c A : ℝ) : Prop :=
  fits b c A (1/2) (1/2) ∧ fits b c A 0 (1/2)

def constraints (b c A : ℝ) : Prop :=
  A+b-1 ≤ c ∧ 2*(A+b-1) ≤ b-c

variable {X r b c A : ℝ}

lemma contains (X r : ℝ) : Diamond22.contains (region X r) X r := by
  unfold Diamond22.contains region
  exact ⟨subset_convexHull ℝ _ (by simp [corners]),
         subset_convexHull ℝ _ (by simp [corners]),
         subset_convexHull ℝ _ (by simp [corners]),
         subset_convexHull ℝ _ (by simp [corners])⟩

lemma bound (α β M : ℝ) (o : 0 ≤ M) (b : α ≤ M)
    (l : α*X + β*(-r) ≤ M) (t : α*X + β*(1-r) ≤ M)
    {u v : ℝ} (mem : (u,v) ∈ region X r) : α*u + β*v ≤ M := by
  let S : Set Plane := {z | α*z.1 + β*z.2 ≤ M}
  have cv : Convex ℝ S := by
    intro z hz w hw a d pa pd total
    change α*z.1 + β*z.2 ≤ M at hz
    change α*w.1 + β*w.2 ≤ M at hw
    change α*(a • z+d • w).1 + β*(a • z+d • w).2 ≤ M
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hz pa,mul_le_mul_of_nonneg_left hw pd,
      congrArg (fun x : ℝ => x*M) total]
  refine convexHull_min ?_ cv mem
  intro z hz
  simp only [corners,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · simpa [S] using o
  · simpa [S] using b
  · exact l
  · exact t

theorem necessary (k : ends b c A) : constraints b c A := by
  obtain ⟨⟨u,v,_,right,top⟩,⟨x,y,left,lower,upper⟩⟩ := k
  have g := bound 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) right
  have h := bound (-1) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) top
  have j := bound (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) left
  have l := bound 1 (-2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) lower
  have z := bound 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) upper
  exact ⟨by linarith only [g,h],by linarith only [j,l,z]⟩

theorem sufficient (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) (k : constraints b c A) : allFits b c A := by
  intro X r xl xh rl rh
  exact ⟨(1-b)*X,-(1-b)*r,Diamond22.fit (convex_convexHull ℝ _) (contains X r)
    xl xh rl rh bl bh cl ch al k.1 k.2⟩

lemma test (f : allFits b c A) : ends b c A :=
  ⟨f _ _ (by norm_num) le_rfl (by norm_num) le_rfl,
   f _ _ le_rfl (by norm_num) (by norm_num) le_rfl⟩

theorem constraints_iff (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) : allFits b c A ↔ constraints b c A :=
  ⟨fun h => necessary (test h), sufficient bl bh cl ch al⟩

theorem ends_iff (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) : ends b c A ↔ constraints b c A :=
  ⟨necessary,fun k => test (sufficient bl bh cl ch al k)⟩

theorem two (bl : 0 ≤ b) (bh : b ≤ 1) (cl : 0 ≤ c) (ch : c ≤ b)
    (al : 0 ≤ A) : allFits b c A ↔ ends b c A :=
  (constraints_iff bl bh cl ch al).trans (ends_iff bl bh cl ch al).symm

#print axioms constraints_iff
#print axioms ends_iff
#print axioms two
end Five.Sharp22
