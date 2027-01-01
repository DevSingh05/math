import Intervals23
/-! A four-label certificate and a coarser-grid obstruction for one parent. -/
noncomputable section
namespace Five.Record23
open Tetra FourVertex Real
open Oblique14 (family)
open Chord15 (Cross)
open Grid16 (trial)
open Bulk20 (Box Lin marks eval contains)
open Bulk20.Sample (side choose)
open Stencil22 (Tile first second test)
open Metric22 (correct cost loss readings)
set_option maxHeartbeats 25000000
set_option maxRecDepth 42000

def parent : Box := ⟨209/512,273/512,144/512,208/512,536/512,1/512,16/512,8/512⟩
def slope : Lin := (27/128,32/128)
def sign (z : Bool) : ℝ := if z then -1 else 1
def tile (z v : Bool) : Tile :=
  ⟨if v then 120/128 else 127/128, if v then 60/128 else 63/128,
    if v then 68/128 else 64/128, v, if z then ![0,1,2] else ![1,0,2]⟩

def fee (z v : Bool) (a h d e t x y : ℚ) :=
  let U := if v then (68/128)*y else if z then 127/128*x+63/128*y else -127/128*x-64/128*y
  let F := if v then -120/128*x-60/128*y else if z then -64/128*y else 64/128*y
  let M := (27/128)*x+(32/128)*y
  (U+F*d)^2+(F*t)^2-8311/8192*((x+a*y-M*d)^2+(h*y-M*e)^2+(M*t)^2)-
    ((16/512)^2+(8/512)^2)*F^2

def bill (z v : Bool) (a h d e t : ℚ) :=
  let x := fee z v a h d e t (-1) 1
  let y := fee z v a h d e t 0 1
  let w := fee z v a h d e t 1 0
  0 < x+y+w ∧ 2*(x^2+y^2+w^2) < (x+y+w)^2

theorem complete : ∀ z v a h d e t : Bool,
    bill z v (side (209/512) (1/512) a) (side (273/512) (1/512) h)
      (side (144/512) (16/512) d) (side (208/512) (16/512) e)
      (side (536/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (z v : Bool) (a h d e t x y : ℚ) :
    correct parent (first (tile z v) 1) (second (tile z v) (sign z)) slope
      (8311/8192) 1 0 a h d e t x y = (fee z v a h d e t x y : ℝ) := by
  unfold correct cost loss parent first second marks eval slope fee
  cases z <;> cases v <;> norm_num [tile,Stencil22.coord,sign] <;> ring

lemma realQ (z v : Bool) (a h d e t : ℚ) (g : bill z v a h d e t) :
    Gram18.good (readings parent (first (tile z v) 1) (second (tile z v) (sign z))
        slope (8311/8192) 1 0 a h d e t) := by
  let f := correct parent (first (tile z v) 1) (second (tile z v) (sign z)) slope
      (8311/8192) 1 0 a h d e t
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

theorem accepted (z v : Bool) : test parent 1 1 0 (sign z) (tile z v) := by
  refine ⟨slope,8311/8192,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (209/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (273/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (144/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (208/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (536/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ _ (complete z v ka kh kd ke kt)

theorem success : Band22.fixed parent := by
  refine ⟨1,1,0,by norm_num,by norm_num,by norm_num [Band22.floor,parent],?_⟩
  intro s hs X r xl xh rl rh
  have sq : (s-1)*(s+1)=0 := by linarith only [hs]
  obtain ⟨z,rfl⟩ : ∃ z, s=sign z := by
    rcases mul_eq_zero.mp sq with q|q
    · exact ⟨false,by norm_num [sign];linarith⟩
    · exact ⟨true,by norm_num [sign];linarith⟩
  rcases le_total r X with h|h
  · refine ⟨tile z false,?_,accepted z false⟩
    norm_num [Stencil22.admissible,tile]
    constructor <;> linarith
  refine ⟨tile z true,?_,accepted z true⟩
  norm_num [Stencil22.admissible,tile]
  constructor <;> linarith

theorem certified {a h x y u p q v : ℝ} (c : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) :=
  Band22.lower c loc (Or.inr success)

theorem no_thirteen : ¬Band22.side parent (12 : Fin 13) := by
  intro h
  have v := Cap22.necessary (i:=(12:Fin 13)) (a:=210/512) (h:=274/512)
    (d:=128/512) (e:=192/512) (t:=528/512) (by decide) h
    (by norm_num [contains,parent,abs_le]) (by norm_num) (by norm_num) (by norm_num)
  norm_num [trial,Cap22.rate] at v

#print axioms certified
#print axioms no_thirteen
end Five.Record23
