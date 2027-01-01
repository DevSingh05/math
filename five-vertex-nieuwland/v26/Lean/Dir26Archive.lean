import Dir26Rigid
/-! A second proof for the same parent, using the actual twelve-band
record. The horizontal direction is fixed across all twelve bands.
The eight rectangles give every required horizontal and vertical interval
for both signs, although their widths differ. -/
noncomputable section
namespace Five.Dir26Archive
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

open Dir26Record (parent sign)
def negative (k : Fin 8) : Bool := decide (k ≠ 0)
def xlo : Fin 8 → ℕ := ![0,9,0,5,0,0,0,1]
def xhi : Fin 8 → ℕ := ![12,12,9,9,5,5,5,12]
def ylo : Fin 8 → ℕ := ![0,2,10,1,7,6,0,0]
def yhi : Fin 8 → ℕ := ![12,12,12,10,10,7,6,2]
def offsets : Fin 8 → (ℚ × ℚ) × (ℚ × ℚ) :=
  ![((178,130),(966,-48)),((966,36),(830,172)),((966,36),(99,-137)),((964,36),(829,171)),((980,37),(100,-139)),((964,36),(98,-137)),((969,36),(833,172)),((979,37),(842,174))]

def tile (k : Fin 8) : Tile :=
  ![(0,0), ((offsets k).1.1/1024,(offsets k).1.2/1024),
           ((offsets k).2.1/1024,(offsets k).2.2/1024)]

def fee (k : Fin 8) (a h d e t x y : ℚ) :=
  let U := (24/25)*((offsets k).1.1*x+(offsets k).2.1*y)/1024
  let F := (if negative k then -1 else 1)*((offsets k).1.2*x+(offsets k).2.2*y)/1024
  let M := 107/1024*x+11/1024*y
  (U+F*(24/25*d+7/25*e))^2+(F*t)^2-139/137*((x+a*y-M*d)^2+(h*y-M*e)^2+(M*t)^2)-
    ((16/512)^2+(8/512)^2)*F^2

def bill (k : Fin 8) (a h d e t : ℚ) :=
  let x := fee k a h d e t (-1) 1
  let y := fee k a h d e t 0 1
  let w := fee k a h d e t 1 0
  0 < x+y+w ∧ 2*(x^2+y^2+w^2) < (x+y+w)^2

theorem complete : ∀ (k : Fin 8) (a h d e t : Bool),
    bill k (side (173/512) (1/512) a) (side (355/512) (1/512) h)
      (side (1872/512) (16/512) d) (side (-624/512) (16/512) e)
      (side (2296/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (k : Fin 8) (a h d e t x y : ℚ) :
    correct parent (first (tile k) (24/25)) (second (tile k) (sign (negative k))) Dir26Record.slope
      (139/137) (24/25) (7/25) a h d e t x y = (fee k a h d e t x y : ℝ) := by
  unfold correct cost loss parent first second marks eval Dir26Record.slope fee
  fin_cases k <;> norm_num [tile,offsets,sign,negative] <;> ring

lemma realQ (k : Fin 8) (a h d e t : ℚ) (g : bill k a h d e t) :
    Gram18.good (readings parent (first (tile k) (24/25)) (second (tile k) (sign (negative k)))
        Dir26Record.slope (139/137) (24/25) (7/25) a h d e t) := by
  let f := correct parent (first (tile k) (24/25)) (second (tile k) (sign (negative k))) Dir26Record.slope
      (139/137) (24/25) (7/25) a h d e t
  have x : f (-1) 1=(fee k a h d e t (-1) 1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using compareQ k a h d e t (-1) 1
  have y : f 0 1=(fee k a h d e t 0 1:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ k a h d e t 0 1
  have w : f 1 0=(fee k a h d e t 1 0:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ k a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧
    0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,w,sub_pos]
  unfold bill at g
  exact_mod_cast g

theorem accepted (k : Fin 8) : test parent (24/25) (24/25) (7/25) (sign (negative k)) (tile k) := by
  refine ⟨Dir26Record.slope,139/137,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (173/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (355/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (1872/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (-624/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (2296/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ (complete k ka kh kd ke kt)


theorem assigned : ∀ (I J : Fin 12) (s : Bool), ∃ k : Fin 8,
    negative k=s ∧ xlo k ≤ I.val ∧ I.val+1≤xhi k ∧ ylo k≤J.val ∧ J.val+1≤yhi k := by
  decide +kernel

theorem shifted (k : Fin 8) :
    Dir26Grid.slab (tile k) (xlo k/24) (xhi k/24) (ylo k/24) (yhi k/24) := by
  fin_cases k
  · refine ⟨272/16384,656/16384,1040/16384,576/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨504/16384,672/16384,-109/16384,-672/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨415/16384,861/16384,-519/16384,-576/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨347/16384,625/16384,-64/16384,-693/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨205/16384,373/16384,-384/16384,-519/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨258/16384,535/16384,-243/16384,-433/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨8/16384,399/16384,25/16384,-472/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]
  · refine ⟨26/16384,292/16384,76/16384,-33/16384,?_,?_,?_,?_⟩
    all_goals intro i;fin_cases i <;> norm_num [xlo,xhi,ylo,yhi,Dir24Kite.sides,tile,offsets]

lemma bounds {L H : ℕ} {i : Fin 12} (l : L≤ i.val) (h : i.val+1≤H) :
    ((L:ℝ)/24≤Band22.start i ∧ Band22.start i≤(H:ℝ)/24) ∧
    ((L:ℝ)/24≤Band22.stop i ∧ Band22.stop i≤(H:ℝ)/24) := by
  have p : (L:ℝ)≤ i.val := by exact_mod_cast l
  have q : (i.val:ℝ)+1≤H := by exact_mod_cast h
  norm_num [Band22.start,Band22.stop]
  split_ands <;> linarith

theorem success : Bands26.adaptive parent := by
  refine ⟨12,by decide,?_⟩
  intro J
  refine ⟨24/25,24/25,7/25,by norm_num,by norm_num,?_ ,?_⟩
  · unfold Band22.floor
    exact le_max_of_le_left (le_abs_self _)
  intro I s hs
  have sq : (s-1)*(s+1)=0 := by linarith only [hs]
  obtain ⟨z,rfl⟩ : ∃ z, s=sign z := by
    rcases mul_eq_zero.mp sq with q|q
    · exact ⟨false,by norm_num [sign];linarith⟩
    · exact ⟨true,by norm_num [sign];linarith⟩
  obtain ⟨k,rfl,a,b,c,d⟩ := assigned I J z
  obtain ⟨a0,a1⟩ := bounds a b
  obtain ⟨b0,b1⟩ := bounds c d
  exact ⟨tile k,Dir26Grid.restrict (shifted k) a0 a1 b0 b1,accepted k⟩

theorem certified {a h x y u p q v : ℝ} (c : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) :=
  Bands26.lower c loc success


#print axioms assigned
#print axioms success
#print axioms certified
end Five.Dir26Archive
