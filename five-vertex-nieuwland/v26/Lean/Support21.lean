import Panel21
import Fee21
/-! Exact support cost for an unknown crossing and an unknown
split of the pole segment. A single moving frame is prescribed.
Translations may depend on the crossing and split. -/
noncomputable section
namespace Five.Support21
open Tetra FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 6600000
set_option maxRecDepth 38000
variable {A B D F G H R : Space} {r C K : ℝ} {P : Solid}

def cloud (A B D R : Space) (r : ℝ) : Solid :=
  ![0,A,B,R-r • D,R+(1-r) • D]
def peak (A B F : Space) := max 0 (max ⟪F,A⟫ ⟪F,B⟫)
def drift (D F G H : Space) := max |⟪F,D⟫| (max |⟪G,D⟫| |⟪H,D⟫|)
def cost (A B D F G H : Space) := peak A B F+peak A B G+peak A B H+drift D F G H
def supports (P : Solid) (F G H : Space) (C : ℝ) :=
  ∃ l m n : ℝ, l+m+n ≤ C ∧ ∀ i, ⟪F,P i⟫≤l ∧ ⟪G,P i⟫≤m ∧ ⟪H,P i⟫≤n
def universal (A B D F G H : Space) (C : ℝ) :=
  ∀ R ∈ convexHull ℝ ({0,A,B}:Set Space), ∀ r : ℝ, 0≤r → r≤1 →
    supports (cloud A B D R r) F G H C

lemma delta (x y z r : ℝ) (k : x+y+z=0) :
    Fee21.side r x + Fee21.side r y + Fee21.side r z ≤ max |x| (max |y| |z|) := by
  let M := max |x| (max |y| |z|)
  have X : |x|≤M := le_max_left _ _
  have Y : |y|≤M := (le_max_left _ _).trans (le_max_right _ _)
  have Z : |z|≤M := (le_max_right _ _).trans (le_max_right _ _)
  have m : 0≤M := (abs_nonneg _).trans X
  have t := congrArg (fun a => r*a) k
  change _ ≤ M
  unfold Fee21.side
  simp only [max_add,add_max,max_le_iff]
  split_ands <;> linarith only [k,t,m,abs_le.mp X,abs_le.mp Y,abs_le.mp Z]

lemma equator (mem : R∈convexHull ℝ ({0,A,B}:Set Space)) (F : Space) :
    ⟪F,R⟫≤peak A B F := by
  have k : Convex ℝ {Z : Space | ⟪F,Z⟫≤peak A B F} := by
    intro X hx Y hy x y px py e
    change ⟪F,X⟫≤_ at hx
    change ⟪F,Y⟫≤_ at hy
    change ⟪F,_⟫≤_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hx px,mul_le_mul_of_nonneg_left hy py,
      congrArg (fun a => a*peak A B F) e]
  refine convexHull_min ?_ k mem
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  change ⟪F,x⟫≤peak A B F
  rcases hx with rfl|rfl|rfl
  · rw [inner_zero_right];exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma limit (mem : R∈convexHull ℝ ({0,A,B}:Set Space)) (pr : 0≤r) (ur : r≤1)
    (F D : Space) (i : Vertex) :
    ⟪F,cloud A B D R r i⟫ ≤ peak A B F + Fee21.side r ⟪F,D⟫ := by
  have k : 0≤Fee21.side r ⟪F,D⟫ := by
    rcases le_total ⟪F,D⟫ 0 with h|h
    · exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pr) h).trans (le_max_left _ _)
    exact (mul_nonneg (sub_nonneg.mpr ur) h).trans (le_max_right _ _)
  have e := equator mem F
  fin_cases i
  · change ⟪F,(0:Space)⟫≤_
    rw [inner_zero_right];exact add_nonneg (le_max_left _ _) k
  · exact le_add_of_le_of_nonneg ((le_max_left _ _).trans (le_max_right _ _)) k
  · exact le_add_of_le_of_nonneg ((le_max_right _ _).trans (le_max_right _ _)) k
  · change ⟪F,R-r • D⟫≤_
    rw [inner_sub_right,real_inner_smul_right,sub_eq_add_neg,←neg_mul]
    exact add_le_add e (le_max_left _ _)
  change ⟪F,R+(1-r) • D⟫≤_
  rw [inner_add_right,real_inner_smul_right]
  exact add_le_add e (le_max_right _ _)

theorem sufficient (balance : F+G+H=0) (b : cost A B D F G H≤C) :
    universal A B D F G H C := by
  intro R mem r pr ur
  have w : ⟪F,D⟫+⟪G,D⟫+⟪H,D⟫=0 := by
    rw [←inner_add_left,←inner_add_left,balance,inner_zero_left]
  have z := delta _ _ _ r w
  refine ⟨_,_,_,?_,fun i => ⟨limit mem pr ur F D i,limit mem pr ur G D i,limit mem pr ur H D i⟩⟩
  unfold cost drift at b
  linarith only [z,b]
#print axioms sufficient
end Five.Support21
