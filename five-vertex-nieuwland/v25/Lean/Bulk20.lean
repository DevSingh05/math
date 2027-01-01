import Bulk20Points
/-! One common fraction toward three independently chosen positions
on the pole segment. The corner correction is uniform over all crossing
points and all positive splits of the prescribed total height. -/
noncomputable section
namespace Five.Bulk20
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Grid16 (trial tpos length2)
open scoped RealInnerProductSpace
set_option maxHeartbeats 9000000
set_option maxRecDepth 38000

def wins (b : Box) := ∃ scheme : Scheme, ∃ (M : Lin) (k : ℝ),
  trial^2 ≤ k ∧
  certificate b (marks scheme.left) (marks scheme.top) (marks scheme.rise) M k

variable {a h x y u p q v : ℝ} {b : Box}

lemma target_form (f : Scheme) (a h x y u p q v i j : ℝ) :
    let Y := target f a h x y u p q v
    let A := eval (marks f.left) i j
    let B := eval (marks f.top) i j
    let D := eval (marks f.rise) i j
    ‖i • (Y 1-Y 0)+j • (Y 2-Y 0)‖^2 =
      (A+a*B+D*(p-x))^2+(h*B+D*(q-y))^2+(D*(u+v))^2 := by
  intro Y A B D
  have z : i • (Y 1-Y 0)+j • (Y 2-Y 0) =
      !₂[A+a*B+D*(p-x),h*B+D*(q-y),D*(u+v)] := by
    ext k;fin_cases k <;> simp [Y,A,B,D,target,eval,marks] <;> ring
  rw [z,←real_inner_self_eq_norm_sq,Shadow9.dot]
  simp;ring

theorem placement (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (hit : wins b) :
    Lift19.opens (family a h x y u p q v) trial := by
  obtain ⟨w,M,k,t,z⟩ := hit
  have pt := add_pos m.pu m.pv
  have pk := (sq_nonneg _).trans t
  apply Lift19.expand m tpos (valid w a h x y u p q v)
  apply Lift19.gram
  intro i j ne
  rw [Lift19.evaluate _ pt]
  apply mul_pos (by unfold length2;positivity)
  have c := sound pk loc z ne
  have l := projected_min a h (p-x) (q-y) (u+v) i j (eval M i j) pt
  have g := mul_le_mul t l (sq_nonneg _) pk
  rw [target_form]
  unfold cost at c
  exact sub_pos.mpr (g.trans_lt (sub_pos.mp c))

theorem uniform (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (hit : wins b) :
    trial < number (hull (family a h x y u p q v)) :=
  Lift19.lower (Oblique14.full m.ph m.pu) tpos (placement m loc hit)

theorem disk (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) (hit : wins b) :
    Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full m.ph m.pu)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
      (Grid16.beats.le.trans (uniform m loc hit).le)
#print axioms placement
#print axioms uniform
#print axioms disk
end Five.Bulk20

noncomputable section
namespace Five.Bulk20.Sample
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Grid16 (trial tpos)
set_option maxHeartbeats 12500000
set_option maxRecDepth 37000

def slab : Box := ⟨201/512,351/512,112/512,560/512,608/512,1/512,16/512,32/512⟩

def choice : Scheme where
  total := 52/128
  left := ![0,0,76/128]
  top := ![0,76/128,0]
  rise := ![0,52/128,13/128]
  base := by intro i;fin_cases i <;> norm_num
  seat := by intro i;fin_cases i <;> norm_num

def payment (a h d e t x y : ℚ) :=
  let A := 76/128*y
  let B := 76/128*x
  let F := (52*x+13*y)/128
  let m := (11*x+40*y)/128
  (A+a*B+F*d)^2+(h*B+F*e)^2+(F*t)^2-
    8311/8192*((x+a*y-m*d)^2+(h*y-m*e)^2+(m*t)^2)-
    (2*(1/512)^2*B^2+(2*(16/512)^2+(32/512)^2)*F^2)
def bill (a h d e t : ℚ) :=
  let x := payment a h d e t (-1) 1
  let y := payment a h d e t 0 1
  let z := payment a h d e t 1 0
  0 < x+y+z ∧ 2*(x^2+y^2+z^2) < (x+y+z)^2

lemma readQ (a h d e t x y : ℚ) :
    correct slab (marks choice.left) (marks choice.top) (marks choice.rise) (11/128,40/128)
      (8311/8192) a h d e t x y = (payment a h d e t x y:ℝ) := by
  unfold correct cost loss slab marks choice eval payment
  push_cast
  norm_num
  ring

lemma realQ (a h d e t : ℚ) (g : bill a h d e t) :
    Gram18.good (readings slab (marks choice.left) (marks choice.top) (marks choice.rise)
      (11/128,40/128) (8311/8192) a h d e t) := by
  let f := correct slab (marks choice.left) (marks choice.top) (marks choice.rise) (11/128,40/128)
      (8311/8192) a h d e t
  have x : f (-1) 1=(payment a h d e t (-1) 1:ℝ) := by simpa only [Rat.cast_neg,Rat.cast_one] using readQ a h d e t (-1) 1
  have y : f 0 1=(payment a h d e t 0 1:ℝ) := by simpa only [Rat.cast_zero,Rat.cast_one] using readQ a h d e t 0 1
  have z : f 1 0=(payment a h d e t 1 0:ℝ) := by simpa only [Rat.cast_zero,Rat.cast_one] using readQ a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧ 0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,z,sub_pos]
  unfold bill at g
  exact_mod_cast g

def side (x y : ℚ) (v : Bool) := if v then x+y else x-y

lemma complete : ∀ i j k l m : Bool,
    bill (side (201/512) (1/512) i) (side (351/512) (1/512) j)
      (side (112/512) (16/512) k) (side (560/512) (16/512) l)
      (side (608/512) (32/512) m) := by
  unfold bill
  decide +kernel

lemma choose (x y : ℚ) (t : ℝ) (g : atEnd x y t) :
    ∃ b, t=(side x y b : ℝ) := by
  rcases g with h|h
  · exact ⟨false,by simpa [side]⟩
  exact ⟨true,by simpa [side]⟩

theorem accepted : wins slab := by
  refine ⟨choice,(11/128,40/128),8311/8192,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨i,rfl⟩ := choose (201/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨j,rfl⟩ := choose (351/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨k,rfl⟩ := choose (112/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨l,rfl⟩ := choose (560/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨m,rfl⟩ := choose (608/512) (32/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ (complete i j k l m)
#print axioms accepted
end Five.Bulk20.Sample
