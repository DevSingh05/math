import Trial16Tip
import Trial16Wing
/-! Assemble the slabs and wings using the longest-edge test.
Index 0 is the third vertex's abscissa, index 1 its altitude.
The other six coordinates describe the two poles. -/
noncomputable section
namespace Five.Trial16
open Tetra FourVertex Box7 Real Cells
set_option maxHeartbeats 5600000
set_option maxRecDepth 36000

def drop (x : Cells.E) := 866025400000 - 1000000000000*x 1
def near (x : Cells.E) := ∀ i : Fin 8, i ≠ 0 → i ≠ 1 →
    |x i-tip i| ≤ min 0.0128 ((0.8660254-x 1)/10)

def works (a b : ℤ) := ∀ x : Cells.E, x 0 ≤ 1/2 → (1-x 0)^2+(x 1)^2≤1 →
    near x → a ≤ drop x → drop x ≤ b → Twin11.success (geom x)

lemma union {a b c : ℤ} (p : works a b) (q : works b c) : works a c := by
  intro x t o g l h
  rcases le_total (drop x) (b:ℝ) with m|m
  · exact p x t o g l m
  exact q x t o g m h

lemma anchor (i : Fin 8) : (center i:ℝ)=1000000000000 * tip i := by
  fin_cases i <;> norm_num [center,tip]

lemma sided {x : Cells.E} {b c : ℤ} (k : (1-x 0)^2+(x 1)^2 ≤ 1)
    (z : drop x ≤ b) (p : b ≤ 866025400000) (t : c≤500000000000)
    (enough : 1000000000000^2 ≤ (1000000000000-c)^2+(866025400000-b)^2) :
    (c:ℝ) ≤ 1000000000000*x 0 := by
  by_contra! g
  have u : (b:ℝ) ≤ 866025400000 := by exact_mod_cast p
  have v : (c:ℝ) ≤ 500000000000 := by exact_mod_cast t
  have s : (1000000000000:ℝ)^2 ≤ (1000000000000-c)^2+(866025400000-b)^2 := by
    exact_mod_cast enough
  unfold drop at z
  have y := pow_le_pow_left₀ (show 0≤866025400000-(b:ℝ) by linarith)
    (show 866025400000-(b:ℝ) ≤ 1000000000000*x 1 by linarith only [z]) 2
  have f := sq_lt_sq₀ (show 0≤1000000000000-(c:ℝ) by linarith)
    (show 0≤1000000000000-1000000000000*x 0 by linarith)
  have d := f.mpr (by linarith only [g])
  linarith only [d,k,s,y]

lemma merge {a b c : ℤ} (centered : Twin11.wins (slab a b)) (off : Twin11.wins (Wing.wing a b c))
    (p : b ≤ 866025400000) (t : c≤500000000000)
    (size : 1000000000000^2 ≤ (1000000000000-c)^2+(866025400000-b)^2)
    (v : min (b/10) 12800000000 ≤ min (b/8) 16000000000)
    (f : min (b/10) 12800000000 = b/10 ∧ b=10*(b/10) ∨
      min (b/10) 12800000000 = 12800000000) :
    works a b := by
  intro x l k n a0 b1
  have left := sided k b1 p t size
  have vd : (↑(min (b/10) 12800000000) : ℝ) ≤ ↑(min (b/8) 16000000000) := by exact_mod_cast v
  have narrow (i : Fin 8) (h0 : i≠0) (h1 : i≠1) :
      |1000000000000*x i - center i| ≤ (↑(min (b/10) 12800000000):ℝ) := by
    rw [anchor,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000000000)]
    obtain ⟨u,r⟩ := le_min_iff.mp (n i h0 h1)
    rcases f with ⟨f,e⟩|f
    · rw [f];unfold drop at b1
      have z : (b:ℝ)=10*↑(b/10) := by exact_mod_cast e
      linarith only [r,z,b1]
    rw [f];push_cast;linarith only [u]
  unfold drop at a0 b1
  rcases le_total (1000000000000*x 0) (500000000000-↑(min (b/8) 16000000000)) with q|q
  · apply off
    intro i
    by_cases h0 : i=0
    · subst i;simp [Wing.wing,center] at q ⊢;constructor <;> linarith only [q,left]
    by_cases h1 : i=1
    · subst i;norm_num [Wing.wing,center];constructor <;> linarith only [a0,b1]
    have e := abs_le.mp (narrow i h0 h1)
    simp only [Wing.wing,ite_eq_right h0,ite_eq_right h1,Int.cast_add,Int.cast_sub]
    constructor <;> linarith only [e]
  apply centered
  intro i
  by_cases h0 : i=0
  · subst i;simp [slab,center] at q ⊢;constructor <;> linarith only [q,l]
  by_cases h1 : i=1
  · subst i;norm_num [slab,center];constructor <;> linarith only [a0,b1]
  have e := abs_le.mp (narrow i h0 h1)
  simp only [slab,ite_eq_right h1,Int.cast_add,Int.cast_sub]
  constructor <;> linarith only [e,vd]

#print axioms merge
end Five.Trial16
