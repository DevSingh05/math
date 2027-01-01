import Panel22
/-! A full five-dimensional representative cell with a different
nonrectangular target at each sign of the diagonal product.
Zero-based record 733 in full1.bin has unsigned bytes
75 154 6 136 55   85 28 71 2   69 23 82 11. -/
noncomputable section
namespace Five.Example22
open Tetra FourVertex Real
open Oblique14 (family)
open Chord15 (Cross)
open Grid16 (trial)
open Bulk20 (Box Lin marks eval contains)
open Bulk20.Sample (side choose)
open Stencil22 (Tile coord first second strong test wins)
open Metric22 (correct cost loss readings)
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000

def parent : Box := ⟨151/512,309/512,208/512,272/512,888/512,1/512,16/512,8/512⟩
def slope : Lin := (15/128,16/128)
def sign (z : Bool) : ℝ := if z then -1 else 1

/-- The two edge permutations are 102 and 210 in target-to-source
order. The vertex permutations below map source to target. -/
def tile (z : Bool) : Tile :=
  if z then ⟨69/128,23/128,82/128,true,![2,1,0]⟩
       else ⟨85/128,28/128,71/128,false,![0,2,1]⟩

theorem both (z : Bool) :
    strong (tile z) ∧ 0<(tile z).y+(tile z).b-1 ∧ (tile z).swap=z := by
  cases z <;> norm_num [tile,strong]

def fee (z : Bool) (a h d e t x y : ℚ) :=
  let U := if z then (-82/128)*x+(-82/128)*y else (28/128)*x+(85/128)*y
  let F := if z then (-46/128)*x+(23/128)*y else (71/128)*x
  let M := (15/128)*x+(16/128)*y
  (U+F*d)^2+(F*t)^2-8311/8192*((x+a*y-M*d)^2+(h*y-M*e)^2+(M*t)^2)-
    ((16/512)^2+(8/512)^2)*F^2

def bill (z : Bool) (a h d e t : ℚ) :=
  let x := fee z a h d e t (-1) 1
  let y := fee z a h d e t 0 1
  let w := fee z a h d e t 1 0
  0 < x+y+w ∧ 2*(x^2+y^2+w^2) < (x+y+w)^2

theorem complete : ∀ z a h d e t : Bool,
    bill z (side (151/512) (1/512) a) (side (309/512) (1/512) h)
      (side (208/512) (16/512) d) (side (272/512) (16/512) e)
      (side (888/512) (8/512) t) := by
  unfold bill
  decide +kernel

lemma compareQ (z : Bool) (a h d e t x y : ℚ) :
    correct parent (first (tile z) 1) (second (tile z) (sign z)) slope
      (8311/8192) 1 0 a h d e t x y = (fee z a h d e t x y : ℝ) := by
  unfold correct cost loss parent first second marks eval slope fee
  cases z <;> norm_num [tile,Stencil22.coord,sign]

lemma realQ (z : Bool) (a h d e t : ℚ) (g : bill z a h d e t) :
    Gram18.good (readings parent (first (tile z) 1) (second (tile z) (sign z))
        slope (8311/8192) 1 0 a h d e t) := by
  let f := correct parent (first (tile z) 1) (second (tile z) (sign z)) slope
      (8311/8192) 1 0 a h d e t
  have x : f (-1) 1=(fee z a h d e t (-1) 1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using compareQ z a h d e t (-1) 1
  have y : f 0 1=(fee z a h d e t 0 1:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ z a h d e t 0 1
  have w : f 1 0=(fee z a h d e t 1 0:ℝ) := by
    simpa only [Rat.cast_zero,Rat.cast_one] using compareQ z a h d e t 1 0
  simp only [Gram18.good,Gram18.form,Fin.sum_univ_three]
  change 0 < f (-1) 1+f 0 1+f 1 0 ∧
    0 < (f (-1) 1+f 0 1+f 1 0)^2-2*((f (-1) 1)^2+(f 0 1)^2+(f 1 0)^2)
  rw [x,y,w,sub_pos]
  unfold bill at g
  exact_mod_cast g

theorem accepted (z : Bool) : test parent 1 1 0 (sign z) (tile z) := by
  refine ⟨slope,8311/8192,by norm_num [trial],?_⟩
  intro a h d e t a0 h0 d0 e0 t0
  obtain ⟨ka,rfl⟩ := choose (151/512) (1/512) a (by push_cast;exact a0)
  obtain ⟨kh,rfl⟩ := choose (309/512) (1/512) h (by push_cast;exact h0)
  obtain ⟨kd,rfl⟩ := choose (208/512) (16/512) d (by push_cast;exact d0)
  obtain ⟨ke,rfl⟩ := choose (272/512) (16/512) e (by push_cast;exact e0)
  obtain ⟨kt,rfl⟩ := choose (888/512) (8/512) t (by push_cast;exact t0)
  exact realQ _ _ _ _ _ _ (complete z ka kh kd ke kt)

theorem success : wins parent 1 1 0 := by
  apply Stencil22.simple
  intro s hs
  have e : (s-1)*(s+1)=0 := by linarith only [hs]
  rcases mul_eq_zero.mp e with h|h
  · rw [show s=1 by linarith only [h]]
    exact ⟨tile false,(both false).1,accepted false⟩
  rw [show s= -1 by linarith only [h]]
  exact ⟨tile true,(both true).1,accepted true⟩

theorem certified {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) := by
  apply Panel22.lower m (by norm_num : (1:ℝ)^2+0^2=1) loc zero_lt_one _ success
  unfold Select21.width
  exact le_trans (by norm_num) (le_max_left _ _)
#print axioms both
#print axioms complete
#print axioms certified
end Five.Example22

/-! The gain beyond a rectangle is necessary here even at the center.
This obstruction applies to any unit row, either sign, either axis
choice and every ordering of the three target points. -/
namespace Five.Example22
open Tetra FourVertex Real Bulk20
open Stencil22 (Tile first second)
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

lemma source (x y M : ℝ) :
    0.87*((x+151/512*y)^2+(309/512*y)^2) ≤
      (x+151/512*y-M*(208/512))^2+(309/512*y-M*(272/512))^2+(M*(888/512))^2 := by
  linarith only [sq_nonneg (x+151/512*y-(100/13)*(208/512)*M),
    sq_nonneg (309/512*y-(100/13)*(272/512)*M),sq_nonneg M]

lemma area_lb (u v p q : ℝ)
    (hit : ∀ x y : ℝ, x≠0 ∨ y≠0 →
      0.87*((x+151/512*y)^2+(309/512*y)^2) < (u*x+v*y)^2+(p*x+q*y)^2) :
    (0.87*(309/512))^2 < (u*q-v*p)^2 := by
  let Y := u^2+p^2
  let X := -(u*v+p*q)
  have low : 0.87<Y := by simpa [Y] using hit 1 0 (Or.inl one_ne_zero)
  have pos : 0<Y := by linarith only [low]
  have col : (u*X+v*Y)^2+(p*X+q*Y)^2=Y*(u*q-v*p)^2 := by unfold X Y;ring
  have h := hit X Y (Or.inr pos.ne')
  rw [col] at h
  apply lt_of_lt_of_le (show (0.87*(309/512))^2 < 0.87*(309/512)^2*Y by
    linarith only [low])
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,sq_nonneg (X+151/512*Y)]

def base (m : Tile) : Fin 3 → Plane :=
  if m.swap then ![(0,0),(0,m.b),(m.y,m.c)] else ![(0,0),(m.b,0),(m.c,m.y)]

lemma reordering (g : Fin 3 → Plane) (i j k : Fin 3) :
    (Five.area (g i) (g j) (g k))^2≤(Five.area (g 0) (g 1) (g 2))^2 := by
  have h := sq_nonneg (Five.area (g 0) (g 1) (g 2))
  by_cases a : i=j
  · subst j;rw [show Five.area (g i) (g i) (g k)=0 by unfold Five.area; ring,zero_pow (by decide)];exact h
  by_cases b : i=k
  · subst k;rw [show Five.area (g i) (g j) (g i)=0 by unfold Five.area; ring,zero_pow (by decide)];exact h
  by_cases c : j=k
  · subst k;rw [show Five.area (g i) (g j) (g j)=0 by unfold Five.area; ring,zero_pow (by decide)];exact h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | (exfalso;apply a;rfl) | (exfalso;apply b;rfl) | (exfalso;apply c;rfl) | (apply le_of_eq; unfold Five.area; ring!)

lemma order_cost (m : Tile) (w s : ℝ) (ss : s^2=1) :
    let A := first m w
    let B := second m s
    (A.1*B.2-A.2*B.1)^2 ≤ (w*m.b*m.y)^2 := by
  intro A B
  let g := base m
  have change (i : Fin 3) : Stencil22.coord m i = g (m.order i) := by
    unfold Stencil22.coord g base;cases m.swap <;>rfl
  have e : A.1*B.2-A.2*B.1=w*s*Five.area (g (m.order 0)) (g (m.order 1)) (g (m.order 2)) := by
    simp only [A,B,first,second,marks,change,Five.area]
    ring
  have b : (Five.area (g 0) (g 1) (g 2))^2=(m.b*m.y)^2 := by
    unfold g base
    cases m.swap <;> norm_num [Five.area]
  rw [e,mul_pow,mul_pow,ss,mul_one]
  exact (mul_le_mul_of_nonneg_left (reordering _ _ _ _) (sq_nonneg w)).trans_eq
    (by rw [b];ring)

theorem necessary {w R S s : ℝ} {m : Tile} (row : R^2+S^2=1)
    (sw : 0≤w) (width : w≤1) (ss : s^2=1) (pb : 0≤m.b) (py : 0≤m.y)
    (cert : Stencil22.test parent w R S s m) : 1.1 < m.b+m.y := by
  obtain ⟨M,k,price,pass⟩ := cert
  have one : 1≤k := le_trans (by norm_num [Grid16.trial]) price
  have loc : contains parent (151/512) (309/512) (208/512) (272/512) (888/512) := by
    norm_num [parent,contains]
  let A := first m w
  let B := second m s
  let d := R*(208/512)+S*(272/512)
  let t : ℝ := 888/512
  have bias := area_lb (A.1+B.1*d) (A.2+B.2*d) (B.1*t) (B.2*t) (by
    intro x y nz
    have h := Metric22.sound row (zero_le_one.trans one) loc pass nz
    have a := source x y (eval M x y)
    have b := mul_le_mul_of_nonneg_right one (show
      0≤(x+151/512*y-eval M x y*(208/512))^2+
         (309/512*y-eval M x y*(272/512))^2+(eval M x y*(888/512))^2 by positivity)
    have z := sub_pos.mp h
    refine lt_of_le_of_lt (a.trans (by simpa only [one_mul] using b)) (z.trans_eq ?_)
    unfold A B d t eval
    ring)
  have eq : (A.1+B.1*d)*(B.2*t)-(A.2+B.2*d)*(B.1*t)=(A.1*B.2-A.2*B.1)*t := by ring
  rw [eq,mul_pow _ t] at bias
  have h := bias.trans_le (mul_le_mul_of_nonneg_right (order_cost m w s ss) (sq_nonneg t))
  by_contra! narrow
  have sum := pow_le_pow_left₀ (add_nonneg pb py) narrow 2
  have up : w*m.b*m.y≤0.3025 := by
    rw [mul_assoc]
    linarith only [sum,sq_nonneg (m.b-m.y),mul_le_mul_of_nonneg_right width (mul_nonneg pb py)]
  have l := pow_le_pow_left₀ (mul_nonneg (mul_nonneg sw pb) py) up 2
  unfold t at h
  linarith only [h,l]
#print axioms necessary
end Five.Example22

namespace Five.Example22
open Tetra FourVertex Real
open Bulk20 (contains)
set_option maxHeartbeats 5500000
set_option maxRecDepth 36000
variable {a h d e t : ℝ}

lemma admissible (loc : contains parent a h d e t) : Grid16.Domain a h d e t := by
  simp only [contains,parent,abs_le] at loc
  have h0 := pow_le_pow_left₀ (show 0≤h by linarith only [loc])
    (show h≤310/512 by linarith only [loc]) 2
  have a0 := pow_le_pow_left₀ (show 0≤a by linarith only [loc])
    (show a≤152/512 by linarith only [loc]) 2
  have a1 := pow_le_pow_left₀ (show 0≤1-a by linarith only [loc])
    (show 1-a≤362/512 by linarith only [loc]) 2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [loc,h0,a0,a1]

/-- Every equatorial crossing and every positive split of the pole heights.
The five grid coordinates need only belong to the closed cell. -/
theorem all_crossings (loc : contains parent a h d e t) {α β r : ℝ}
    (ax : Grid16.unit α) (byy : Grid16.unit β) (lo : 0<r) (hi : r<1) :
    Grid16.trial < number (hull (Grid16.point a h d e t α β r)) := by
  apply certified (Grid16.insert (admissible loc) ax byy lo hi)
  convert loc using 1 <;> ring

lemma width_le {R S : ℝ} (m : Grid16.Domain a h d e t) (row : R^2+S^2=1) :
    Select21.width a h R S≤1 := by
  have bound (x : ℝ) (l : x^2+h^2≤1) : |x*R+h*S|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    have g := congrArg (fun y => (x^2+h^2)*y) row
    linarith only [g,l,sq_nonneg (x*S-h*R)]
  refine max_le ?_ (max_le (bound a m.l) (bound (a-1) ?_))
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs];linarith only [row,sq_nonneg S]
  linarith only [m.b]

/-- Even allowing a different horizontal row, a tile passing the corrected
test must use excess greater than 1/10. -/
theorem excess {m : Stencil22.Tile} {R S s w : ℝ} (row : R^2+S^2=1) (ss : s^2=1)
    (sw : 0<w) (loc : contains parent a h d e t) (kw : w≤Select21.width a h R S)
    (pb : 0≤m.b) (py : 0≤m.y) (cert : Stencil22.test parent w R S s m) :
    1/10 < m.y+m.b-1 := by
  have j := necessary row sw.le (kw.trans (width_le (admissible loc) row)) ss pb py cert
  linarith only [j]
#print axioms all_crossings
#print axioms excess
end Five.Example22
