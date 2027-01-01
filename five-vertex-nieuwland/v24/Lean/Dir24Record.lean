import Bands24
/-! A cell certified by four oblique triangles. The signed grid
indices are (65,105,26,−2,40), with horizontal direction (3,−4)/5.
The two Boolean indices select the negative sign and the upper half. -/
noncomputable section
namespace Five.Dir24Record
open Tetra FourVertex Real
open Oblique14 (family)
open Chord15 (Cross)
open Grid16 (trial)
open Bulk20 (Box Lin marks eval contains)
open Bulk20.Sample (side choose)
open Offset24 (Tile first second test)
open Metric22 (correct cost loss readings)
set_option maxHeartbeats 28000000
set_option maxRecDepth 46000

def parent : Box := ⟨131/512,211/512,848/512,-48/512,648/512,1/512,16/512,8/512⟩
def slope : Lin := (49/128,11/128)
def sign (z : Bool) : ℝ := if z then -1 else 1
def offsets (z v : Bool) : (ℚ × ℚ) × (ℚ × ℚ) :=
  if z then
    if v then ((-38,36),(-102,-26)) else ((-42,34),(-101,-27))
  else
    if v then ((42,34),(101,-27)) else ((-38,-36),(78,-47))

def tile (z v : Bool) : Tile :=
  ![(0,0), ((offsets z v).1.1/128,(offsets z v).1.2/128),
           ((offsets z v).2.1/128,(offsets z v).2.2/128)]

def fee (z v : Bool) (a h d e t x y : ℚ) :=
  let U := (99/128)*((offsets z v).1.1*x+(offsets z v).2.1*y)/128
  let F := (if z then -1 else 1)*((offsets z v).1.2*x+(offsets z v).2.2*y)/128
  let M := 49/128*x+11/128*y
  (U+F*(3/5*d-4/5*e))^2+(F*t)^2-8311/8192*((x+a*y-M*d)^2+(h*y-M*e)^2+(M*t)^2)-
    ((16/512)^2+(8/512)^2)*F^2

def bill (z v : Bool) (a h d e t : ℚ) :=
  let x := fee z v a h d e t (-1) 1
  let y := fee z v a h d e t 0 1
  let w := fee z v a h d e t 1 0
  0 < x+y+w ∧ 2*(x^2+y^2+w^2) < (x+y+w)^2

theorem complete : ∀ z v a h d e t : Bool,
    bill z v (side (131/512) (1/512) a) (side (211/512) (1/512) h)
      (side (848/512) (16/512) d) (side (-48/512) (16/512) e)
      (side (648/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (z v : Bool) (a h d e t x y : ℚ) :
    correct parent (first (tile z v) (99/128)) (second (tile z v) (sign z)) slope
      (8311/8192) (3/5) (-4/5) a h d e t x y = (fee z v a h d e t x y : ℝ) := by
  unfold correct cost loss parent first second marks eval slope fee
  cases z <;> cases v <;> norm_num [tile,offsets,sign] <;> ring

lemma realQ (z v : Bool) (a h d e t : ℚ) (g : bill z v a h d e t) :
    Gram18.good (readings parent (first (tile z v) (99/128)) (second (tile z v) (sign z))
        slope (8311/8192) (3/5) (-4/5) a h d e t) := by
  let f := correct parent (first (tile z v) (99/128)) (second (tile z v) (sign z)) slope
      (8311/8192) (3/5) (-4/5) a h d e t
  have x : f (-1) 1=(fee z v a h d e t (-1) 1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using compareQ z v a h d e t (-1) 1
  have y : f 0 1=(fee z v a h d e t 0 1:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ z v a h d e t 0 1
  have w : f 1 0=(fee z v a h d e t 1 0:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ z v a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧
    0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,w,sub_pos]
  unfold bill at g
  exact_mod_cast g

theorem accepted (z v : Bool) : test parent (99/128) (3/5) (-4/5) (sign z) (tile z v) := by
  refine ⟨slope,8311/8192,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (131/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (211/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (848/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (-48/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (648/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ _ (complete z v ka kh kd ke kt)

theorem oblique (z v : Bool) (i j : Fin 3) (ne : i≠j) :
    (tile z v i).1 ≠ (tile z v j).1 ∧ (tile z v i).2 ≠ (tile z v j).2 := by
  fin_cases i <;> fin_cases j <;> cases z <;> cases v <;>
    first | exact (ne rfl).elim | norm_num [tile,offsets]

theorem lower_labels (z : Bool) : Dir24Kite.lower (tile z false) := by
  cases z
  · refine ⟨152/512,174/512,188/512,166/512,by norm_num,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [Dir24Kite.sides,tile,offsets]
  · refine ⟨404/512,510/512,108/512,2/512,by norm_num,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [Dir24Kite.sides,tile,offsets]

theorem upper_labels (z : Bool) : Dir24Kite.upper (tile z true) := by
  cases z
  · refine ⟨0,54/512,108/512,54/512,by norm_num,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [Dir24Kite.sides,tile,offsets]
  · refine ⟨408/512,460/512,104/512,52/512,by norm_num,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [Dir24Kite.sides,tile,offsets]

theorem success : Bands24.adaptive parent := by
  refine ⟨99/128,3/5,-4/5,by norm_num,by norm_num,
    by norm_num [Band22.floor,parent,abs_of_neg,le_max_iff],?_⟩
  intro s hs
  have sq : (s-1)*(s+1)=0 := by linarith only [hs]
  obtain ⟨z,rfl⟩ : ∃ z, s=sign z := by
    rcases mul_eq_zero.mp sq with q|q
    · exact ⟨false,by norm_num [sign];linarith⟩
    · exact ⟨true,by norm_num [sign];linarith⟩
  exact ⟨⟨_,lower_labels z,accepted z false⟩,⟨_,upper_labels z,accepted z true⟩⟩

theorem certified {a h x y u p q v : ℝ} (c : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) :=
  Bands24.lower c loc success

theorem all_crossings {a h d e t α β r : ℝ}
    (loc : contains parent a h d e t)
    (x : Grid16.unit α) (y : Grid16.unit β) (lo : 0<r) (hi : r<1) :
    trial < number (hull (Grid16.point a h d e t α β r)) := by
  have dom : Grid16.Domain a h d e t := by
    simp only [contains,parent,abs_le] at loc
    have h0 := pow_le_pow_left₀ (show 0≤h by linarith only [loc])
      (show h≤212/512 by linarith only [loc]) 2
    have a0 := pow_le_pow_left₀ (show 0≤a by linarith only [loc])
      (show a≤132/512 by linarith only [loc]) 2
    have a1 := pow_le_pow_left₀ (show 0≤1-a by linarith only [loc])
      (show 1-a≤382/512 by linarith only [loc]) 2
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [loc,h0,a0,a1]
  apply certified (Grid16.insert dom x y lo hi)
  convert loc using 1 <;> ring

#print axioms oblique
#print axioms success
#print axioms certified
#print axioms all_crossings
end Five.Dir24Record
