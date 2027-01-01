import Bands26
/-! An explicit direction change across the two folded height intervals.
Signed bins (86,177,58,-20,143). The crossing and both sign choices are free. -/
noncomputable section
namespace Five.Dir26Record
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

def parent : Box := ⟨173/512,355/512,1872/512,-624/512,2296/512,1/512,16/512,8/512⟩
def slope : Lin := (107/1024,11/1024)
def sign (z : Bool) : ℝ := if z then -1 else 1
def R (j : Fin 2) : ℚ := if j=0 then 1 else 24/25
def S (j : Fin 2) : ℚ := if j=0 then 0 else 7/25

def offsets (j i : Fin 2) (z : Bool) : (ℚ × ℚ) × (ℚ × ℚ) :=
  if j=0 then
    if i=0 then (if z then ((-107,129),(-947,-48)) else ((211,117),(990,-65)))
    else (if z then ((961,45),(846,173)) else ((160,124),(974,-57)))
  else
    if i=0 then (if z then ((974,44),(147,-130)) else ((229,124),(984,-57)))
    else (if z then ((973,44),(789,172)) else ((178,130),(966,-48)))

def tile (J I : Fin 2) (z : Bool) : Tile :=
  ![(0,0), ((offsets J I z).1.1/1024,(offsets J I z).1.2/1024),
           ((offsets J I z).2.1/1024,(offsets J I z).2.2/1024)]

def fee (J I : Fin 2) (z : Bool) (a h d e t x y : ℚ) :=
  let U := (R J)*((offsets J I z).1.1*x+(offsets J I z).2.1*y)/1024
  let F := (if z then -1 else 1)*((offsets J I z).1.2*x+(offsets J I z).2.2*y)/1024
  let M := 107/1024*x+11/1024*y
  (U+F*(R J*d+S J*e))^2+(F*t)^2-139/137*((x+a*y-M*d)^2+(h*y-M*e)^2+(M*t)^2)-
    ((16/512)^2+(8/512)^2)*F^2

def bill (J I : Fin 2) (z : Bool) (a h d e t : ℚ) :=
  let x := fee J I z a h d e t (-1) 1
  let y := fee J I z a h d e t 0 1
  let w := fee J I z a h d e t 1 0
  0 < x+y+w ∧ 2*(x^2+y^2+w^2) < (x+y+w)^2

theorem complete : ∀ (J I : Fin 2) (z a h d e t : Bool),
    bill J I z (side (173/512) (1/512) a) (side (355/512) (1/512) h)
      (side (1872/512) (16/512) d) (side (-624/512) (16/512) e)
      (side (2296/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (J I : Fin 2) (z : Bool) (a h d e t x y : ℚ) :
    correct parent (first (tile J I z) (R J)) (second (tile J I z) (sign z)) slope
      (139/137) (R J) (S J) a h d e t x y = (fee J I z a h d e t x y : ℝ) := by
  unfold correct cost loss parent first second marks eval slope fee
  fin_cases J <;> fin_cases I <;> cases z <;> norm_num [R,S,tile,offsets,sign] <;> ring

lemma realQ (J I : Fin 2) (z : Bool) (a h d e t : ℚ) (g : bill J I z a h d e t) :
    Gram18.good (readings parent (first (tile J I z) (R J)) (second (tile J I z) (sign z))
        slope (139/137) (R J) (S J) a h d e t) := by
  let f := correct parent (first (tile J I z) (R J)) (second (tile J I z) (sign z)) slope
      (139/137) (R J) (S J) a h d e t
  have x : f (-1) 1=(fee J I z a h d e t (-1) 1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using compareQ J I z a h d e t (-1) 1
  have y : f 0 1=(fee J I z a h d e t 0 1:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ J I z a h d e t 0 1
  have w : f 1 0=(fee J I z a h d e t 1 0:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ J I z a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧
    0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,w,sub_pos]
  unfold bill at g
  exact_mod_cast g

theorem accepted (J I : Fin 2) (z : Bool) : test parent (R J) (R J) (S J) (sign z) (tile J I z) := by
  refine ⟨slope,139/137,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (173/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (355/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (1872/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (-624/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (2296/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ _ _ (complete J I z ka kh kd ke kt)

theorem oblique (J I : Fin 2) (z : Bool) (i j : Fin 3) (ne : i≠j) :
    (tile J I z i).1 ≠ (tile J I z j).1 ∧ (tile J I z i).2 ≠ (tile J I z j).2 := by
  fin_cases i <;> fin_cases j <;> fin_cases J <;> fin_cases I <;> cases z <;>
    first | exact (ne rfl).elim | norm_num [tile,offsets]

theorem shifted (J I : Fin 2) (z : Bool) :
    Dir26Grid.slab (tile J I z) (Band22.start I) (Band22.stop I)
      (Band22.start J) (Band22.stop J) := by
  fin_cases J <;> fin_cases I <;> cases z
  · refine ⟨201/16384,398/16384,1182/16384,1077/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨15157/16384,15788/16384,789/16384,136/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨489/16384,663/16384,1084/16384,919/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨162/16384,387/16384,234/16384,-122/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨266/16384,496/16384,992/16384,866/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨208/16384,464/16384,-416/16384,-688/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨498/16384,690/16384,798/16384,610/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]
  · refine ⟨228/16384,434/16384,-166/16384,-412/16384,?_,?_,?_,?_⟩
    all_goals intro k;fin_cases k <;> norm_num [Band22.start,Band22.stop,Dir24Kite.sides,tile,offsets]

theorem success : Bands26.adaptive parent := by
  refine ⟨2,by decide,?_⟩
  intro J
  refine ⟨R J,R J,S J,?_,?_,?_,?_⟩
  · fin_cases J <;> norm_num [R,S]
  · fin_cases J <;> norm_num [R]
  · unfold Band22.floor
    exact le_max_of_le_left (le_abs_self _)
  intro I s hs
  have sq : (s-1)*(s+1)=0 := by linarith only [hs]
  obtain ⟨z,rfl⟩ : ∃ z, s=sign z := by
    rcases mul_eq_zero.mp sq with q|q
    · exact ⟨false,by norm_num [sign];linarith⟩
    · exact ⟨true,by norm_num [sign];linarith⟩
  exact ⟨_,shifted J I z,accepted J I z⟩

theorem certified {a h x y u p q v : ℝ} (c : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) :=
  Bands26.lower c loc success

theorem all_crossings {a h d e t α β r : ℝ}
    (loc : contains parent a h d e t)
    (x : Grid16.unit α) (y : Grid16.unit β) (lo : 0<r) (hi : r<1) :
    trial < number (hull (Grid16.point a h d e t α β r)) := by
  have dom : Grid16.Domain a h d e t := by
    simp only [contains,parent,abs_le] at loc
    have h0 := pow_le_pow_left₀ (show 0≤h by linarith only [loc])
      (show h≤356/512 by linarith only [loc]) 2
    have a0 := pow_le_pow_left₀ (show 0≤a by linarith only [loc])
      (show a≤174/512 by linarith only [loc]) 2
    have a1 := pow_le_pow_left₀ (show 0≤1-a by linarith only [loc])
      (show 1-a≤340/512 by linarith only [loc]) 2
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [loc,h0,a0,a1]
  apply certified (Grid16.insert dom x y lo hi)
  convert loc using 1 <;> ring

#print axioms oblique
#print axioms success
#print axioms certified
#print axioms all_crossings
end Five.Dir26Record
