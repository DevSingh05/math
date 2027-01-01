import Passage20
/-! A closed parent cell covered by four different target triangles. -/
noncomputable section
namespace Five.Bulk20.Mixed21
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
open Grid16 (trial)
open Sample (choose side)
set_option maxHeartbeats 26000000
set_option maxRecDepth 48000

def dx (i : Bool) : ℚ := if i then 408/512 else 392/512
def ey (j : Bool) : ℚ := if j then -40/512 else -56/512
def child (i j : Bool) : Box :=
  ⟨17/512,61/512,dx i,ey j,88/512,1/512,8/512,8/512⟩
def parent : Box := ⟨17/512,61/512,400/512,-48/512,88/512,1/512,16/512,8/512⟩
def level (i j : Bool) : ℚ := if j then 0 else if i then 4/128 else 5/128
def along (i j : Bool) : ℚ := if j then (if i then 74/128 else 70/128) else 46/128
def slope (i j : Bool) : ℚ :=
  if j then (if i then 152/128 else 158/128) else (if i then 151/128 else 156/128)
def scheme (i j : Bool) : Scheme where
  total := level i j
  left := ![0,along i j,0]
  top := ![0,0,1-(level i j : ℝ)]
  rise := ![0,level i j,level i j]
  base := by intro k;fin_cases k <;> cases i <;> cases j <;> norm_num [level,along]
  seat := by intro k;fin_cases k <;> cases i <;> cases j <;> norm_num [level]

def fee (i j : Bool) (a h d e t x y : ℚ) :=
  let A := along i j*x
  let B := (1-level i j)*y
  let F := level i j*x+level i j*y
  let m := slope i j*x+3/128*y
  (A+a*B+F*d)^2+(h*B+F*e)^2+(F*t)^2-
    8311/8192*((x+a*y-m*d)^2+(h*y-m*e)^2+(m*t)^2)-
    (2*(1/512)^2*B^2+(2*(8/512)^2+(8/512)^2)*F^2)

def bill (i j : Bool) (a h d e t : ℚ) :=
  let x := fee i j a h d e t (-1) 1
  let y := fee i j a h d e t 0 1
  let z := fee i j a h d e t 1 0
  0 < x+y+z ∧ 2*(x^2+y^2+z^2) < (x+y+z)^2

lemma complete : ∀ i j a h d e t : Bool,
    bill i j (side (17/512) (1/512) a) (side (61/512) (1/512) h)
      (side (dx i) (8/512) d) (side (ey j) (8/512) e)
      (side (88/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (i j : Bool) (a h d e t x y : ℚ) :
    correct (child i j) (marks (scheme i j).left) (marks (scheme i j).top)
      (marks (scheme i j).rise) (slope i j,3/128) (8311/8192) a h d e t x y =
      (fee i j a h d e t x y:ℝ) := by
  unfold correct cost loss child marks scheme eval fee
  push_cast
  norm_num

lemma realQ (i j : Bool) (a h d e t : ℚ) (g : bill i j a h d e t) :
    Gram18.good (readings (child i j) (marks (scheme i j).left) (marks (scheme i j).top)
      (marks (scheme i j).rise) (slope i j,3/128) (8311/8192) a h d e t) := by
  let f := correct (child i j) (marks (scheme i j).left) (marks (scheme i j).top)
      (marks (scheme i j).rise) (slope i j,3/128) (8311/8192) a h d e t
  have x : f (-1) 1=(fee i j a h d e t (-1) 1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using compareQ i j a h d e t (-1) 1
  have y : f 0 1=(fee i j a h d e t 0 1:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ i j a h d e t 0 1
  have z : f 1 0=(fee i j a h d e t 1 0:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ i j a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧
    0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,z,sub_pos]
  unfold bill at g
  exact_mod_cast g

theorem accepted (i j : Bool) : wins (child i j) := by
  refine ⟨scheme i j,(slope i j,3/128),8311/8192,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (17/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (61/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (dx i) (8/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (ey j) (8/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (88/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ _ (complete i j ka kh kd ke kt)

theorem cover {a h d e t : ℝ} (w : contains parent a h d e t) :
    ∃ i j, contains (child i j) a h d e t := by
  simp only [contains,parent,abs_le] at w
  have u : ∃ i, |d-(dx i : ℝ)| ≤ 8/512 := by
    by_cases h : d ≤ 400/512
    · refine ⟨false,?_⟩;norm_num [dx,abs_le];constructor <;> linarith
    · refine ⟨true,?_⟩;norm_num [dx,abs_le];constructor <;> linarith
  have v : ∃ j, |e-(ey j : ℝ)| ≤ 8/512 := by
    by_cases h : e ≤ -48/512
    · refine ⟨false,?_⟩;norm_num [ey,abs_le];constructor <;> linarith
    · refine ⟨true,?_⟩;norm_num [ey,abs_le];constructor <;> linarith
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i,j,abs_le.mpr w.1,abs_le.mpr w.2.1,hi,hj,abs_le.mpr w.2.2.2.2⟩

theorem certified {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) := by
  obtain ⟨i,j,w⟩ := cover loc
  exact uniform m w (accepted i j)
#print axioms certified
end Five.Bulk20.Mixed21
