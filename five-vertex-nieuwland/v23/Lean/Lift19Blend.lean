import Lift19Criterion
/-! Lift each vertex towards an independently chosen pole using a
common fraction. All three target side lengths are independent of
the crossing point and of the split of the total height. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Chord15 (Cross)
open Gram18 (Tri Order edge dot image lengths basepoint axis ray good)
open Grid16 (length2 trial)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5400000
set_option maxRecDepth 33000

abbrev Choice := Fin 3 → Bool
def val (b : Bool) : ℝ := if b then 1 else 0

def step (b : Choice) : Tri :=
  ![val (b 2)-val (b 1),val (b 2)-val (b 0),val (b 1)-val (b 0)]

def target (a h d e t l : ℝ) (b : Choice) : Tri :=
  fun i => (1-l)^2*edge a h i+2*(1-l)*l*step b i*dot a h d e i+
    l^2*(step b i)^2*length2 d e t

def move (P : Solid) (a h l : ℝ) (b : Choice) : Target :=
  fun i => (1-l) • basepoint a h i + l • (if b i then P 4 else P 3)

variable {a h x y u p q v d e t l s : ℝ} {P : Solid} {b : Choice}

lemma valid (a h x y u p q v : ℝ) (b : Choice) (pl : 0≤l) (tl : l≤1) (i : Fin 3) :
    let P := family a h x y u p q v
    move P a h l b i ∈ hull P := by
  intro P
  have e : basepoint a h i ∈ hull P := by
    apply subset_convexHull
    exact ⟨i.castSucc.castSucc,by fin_cases i <;> rfl⟩
  have f : (if b i then P 4 else P 3) ∈ hull P := by
    split <;> exact subset_convexHull ℝ _ (Set.mem_range_self _)
  exact (convex_convexHull ℝ _) e f (sub_nonneg.mpr tl) pl (sub_add_cancel _ _)

lemma shift (P : Solid) (a h l : ℝ) (b : Choice) (i j : Fin 3) :
    move P a h l b j-move P a h l b i =
      (1-l) • (basepoint a h j-basepoint a h i) +
        (l*(val (b j)-val (b i))) • (P 4-P 3) := by
  unfold move val
  cases b i <;> cases b j <;> simp [smul_sub,neg_smul] <;> abel

lemma distance (A D : Space) (l z : ℝ) :
    ‖(1-l) • A + (l*z) • D‖^2 =
      (1-l)^2*‖A‖^2+2*(1-l)*l*z*⟪D,A⟫+l^2*z^2*‖D‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm D A,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

lemma original (P : Solid) (b : Choice) (a h l : ℝ)
    (g : P 4-P 3=axis d e t) :
    sides (move P a h l b)=target a h d e t l b := by
  let W := move P a h l b
  have z : ‖axis d e t‖^2=length2 d e t := by
    rw [←real_inner_self_eq_norm_sq,Shadow9.dot];simp [axis,length2];ring
  have side_eq (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (m : val (b j)-val (b i)=step b k)
      (n : ⟪axis d e t,basepoint a h j-basepoint a h i⟫=dot a h d e k) :
      ‖W j-W i‖^2=target a h d e t l b k := by
    unfold W
    rw [shift,g,distance,m,n,z,Gram18.side _ _ _ _ _ ij ik jk]
    rfl
  funext i
  fin_cases i
  · change ‖(W 2-W 0)-(W 1-W 0)‖^2=_
    rw [sub_sub_sub_cancel_right]
    apply side_eq 1 2 0 (by decide) (by decide) (by decide) rfl
    simp [axis,basepoint,Shadow9.dot,dot];ring
  · apply side_eq 0 2 1 (by decide) (by decide) (by decide) rfl
    simp [axis,basepoint,Shadow9.dot,dot];ring
  apply side_eq 0 1 2 (by decide) (by decide) (by decide) rfl
  simp [axis,basepoint,Shadow9.dot,dot]
#print axioms original
end Five.Lift19
