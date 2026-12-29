import AtlasTree
import Sector8
/-! Closed, variable-height slabs and the order tests on integer boxes. -/
namespace Five.Atlas
open Box7 Box7.Pack Tetra FourVertex Cells

def least (l u : ℤ) := max 0 (max l (-u))
def wrong (B : Box) : Prop :=
  B.hi 4 + 2 < least (B.lo 7) (B.hi 7) ∨
  (0 ≤ B.lo 1 ∧ (
    (B.hi 1+3)^2 < (least (B.lo 3) (B.hi 3))^2+(least (B.lo 4) (B.hi 4))^2 ∨
    (B.hi 1+3)^2 < (least (B.lo 6) (B.hi 6))^2+(least (B.lo 7) (B.hi 7))^2))

instance (B : Box) : Decidable (wrong B) := by unfold wrong;infer_instance

lemma wrong_sound {B : Box} {q : Node} (h : InBox q B) (u : order q) : ¬wrong B := by
  have abs (i) : least (B.lo i) (B.hi i) ≤ |q i| :=
    max_le (abs_nonneg _) (max_le ((h i).1.trans (le_abs_self _))
      ((neg_le_neg (h i).2).trans (neg_le_abs _)))
  have sq (i) : (least (B.lo i) (B.hi i))^2 ≤ (q i)^2 := by
    rw [← sq_abs (q i)]
    exact pow_le_pow_left₀ (le_max_left 0 _) (abs i) _
  rintro (k|⟨p,y⟩)
  · exact k.not_ge ((abs 7).trans (u.1.trans (by linarith only [(h 4).2])))
  have bound := pow_le_pow_left₀ (by linarith only [p,(h 1).1] : 0 ≤ q 1+3)
    (show q 1+3 ≤ B.hi 1+3 by linarith only [(h 1).2]) 2
  rcases y with k|k
  · exact k.not_ge ((add_le_add (sq 3) (sq 4)).trans (u.2.1.trans bound))
  · exact k.not_ge ((add_le_add (sq 6) (sq 7)).trans (u.2.2.trans bound))

def base (B : Box) := max 0 (max (1-B.lo 3) (1-B.lo 6))
def spanZ (B : Box) := B.hi 4 + 1 + max 0 (1-B.lo 7)
def pay (B : Box) (h : ℤ) :=
  100722384 * (h*(h+base B)+1000000000000*spanZ B) ≤ 100000000000000000000*h
def slab (B : Box) : Prop := pay B (B.lo 1-1) ∧ pay B (B.hi 1+1)
instance (B h) : Decidable (pay B h) := by unfold pay;infer_instance
instance (B) : Decidable (slab B) := by unfold slab;infer_instance

lemma between {u v z a b : ℝ} (l : u ≤ z) (h : z ≤ v)
    (lo : u^2+a*u+b ≤ 0) (hi : v^2+a*v+b ≤ 0) : z^2+a*z+b ≤ 0 := by
  rcases le_total (u+v+a) 0 with e|e
  · linarith only [lo,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l)
      (show z+u+a ≤ 0 by linarith only [e,h])]
  · linarith only [hi,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ v+z+a by linarith only [e,l])]

def bill (B : Box) (z : ℝ) : Prop :=
  z^2 + ((base B:ℝ) - 100000000000000000000/100722384)*z +
    1000000000000*(spanZ B:ℝ) ≤ 0

lemma bill_of (B : Box) (h : ℤ) (k : pay B h) : bill B h := by
  have a : 100722384 * ((h:ℝ)*(h+(base B:ℝ))+1000000000000*(spanZ B:ℝ))
      ≤ 100000000000000000000*(h:ℝ) := by unfold pay at k;exact_mod_cast k
  unfold bill
  linarith only [a]

set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
theorem slab_sound {B : Box} {q : Node} {x : Cells.E}
    (h : InBox q B) (g : Zone.Reduced x) (c : close x q) (k : slab B) :
    Origin.scale < number (hull (geom x)) := by
  obtain ⟨co,a,ph,_,_,p,v,d,e⟩ := g
  have y := Box7.genuine co
  have u : 0 < x 1 := by linarith only [ph.1]
  have pos : 0 < x 4 := by linarith only [p]
  have lo (j) : (B.lo j:ℝ)-1 ≤ 1000000000000*x j := by
    have b : (B.lo j:ℝ) ≤ q j := by exact_mod_cast (h j).1
    linarith only [b,(abs_lt.mp (error c j)).2]
  have hi (j) : 1000000000000*x j ≤ (B.hi j:ℝ)+1 := by
    have b : (q j:ℝ) ≤ B.hi j := by exact_mod_cast (h j).2
    linarith only [b,(abs_lt.mp (error c j)).1]
  have l : (((B.lo 1-1:ℤ):ℝ)) ≤ 1000000000000*x 1 := by push_cast;exact lo 1
  have r : 1000000000000*x 1 ≤ (((B.hi 1+1:ℤ):ℝ)) := by push_cast;exact hi 1
  have m := between l r (bill_of B _ k.1) (bill_of B _ k.2)
  have w : max (x 1) (max (x 3) (x 6)) = x 1 := by
    apply max_eq_left
    rw [max_le_iff]
    exact ⟨by nlinarith only [u,d,sq_nonneg (x 4)],by nlinarith only [u,e,sq_nonneg (x 7)]⟩
  have w' : max 0 (max (x 4) (x 7)) = x 4 := by
    rw [max_eq_left (abs_le.mp v).2,max_eq_right pos.le]
  have b1 : 1000000000000*Sector8.rangeY x ≤ 1000000000000*x 1 + base B := by
    rw [Sector8.rangeY,w]
    have f : -(base B:ℝ) ≤ 1000000000000*min 0 (min (x 3) (x 6)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000000000),
        mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000000000)]
      unfold base
      push_cast
      rw [le_min_iff,le_min_iff]
      have a : (0:ℝ) ≤ max 0 (max (1-(B.lo 3:ℝ)) (1-(B.lo 6:ℝ))) := le_max_left _ _
      have t := le_max_right (0:ℝ) (max (1-(B.lo 3:ℝ)) (1-(B.lo 6:ℝ)))
      exact ⟨by linarith,by linarith only [lo 3,(max_le_iff.mp t).1],
        by linarith only [lo 6,(max_le_iff.mp t).2]⟩
    linarith only [f]
  have b2 : 1000000000000*Sector8.rangeZ x ≤ spanZ B := by
    rw [Sector8.rangeZ,w']
    unfold spanZ
    push_cast
    rcases le_total 0 (x 7) with t|t
    · rw [min_eq_left (le_min pos.le t)]
      linarith only [hi 4,le_max_left (0:ℝ) (1-(B.lo 7:ℝ))]
    · rw [min_eq_right (by linarith only [t,pos] : x 7 ≤ x 4),min_eq_right t]
      linarith only [hi 4,lo 7,le_max_right (0:ℝ) (1-(B.lo 7:ℝ))]
  refine lt_of_lt_of_le (by linarith only [Origin.scale_interval.2] : Origin.scale < 1.00722384)
    (Five.lower y (by norm_num) (Sector8.range_fit ⟨a.1,by linarith only [a.2]⟩ u (by norm_num) ?_))
  linarith only [mul_le_mul_of_nonneg_left b1 u.le,b2,m]
#print axioms slab_sound
#print axioms wrong_sound
end Five.Atlas
