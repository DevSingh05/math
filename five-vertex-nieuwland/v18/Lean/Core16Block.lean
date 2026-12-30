import Core16Limit
/-! Obstruction for a whole neighborhood, allowing a continuous
choice of the two orthogonal projection rows. -/
noncomputable section
namespace Five.Core16
open Tetra FourVertex Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000
variable {a h b x y u p q v s k l d e : ℝ}

def Route (a h b x y u p q v s : ℝ) :=
  ∃ k l d e : ℝ, Lens s k l d e ∧ Inside a h k l d e b h 0 ∧
    Inside a h k l d e x y (-u) ∧ Inside a h k l d e p q v

/-- Send the two endpoints of the unit edge onto the same two points.
For the second order reflect the first coordinate of the moving triangle. -/
def Pinned (a h x y u p q v s : ℝ) :=
    Route a h a x y u p q v s ∨ Route a h (1-a) (1-x) y u (1-p) q v s

lemma lean_angle (f : Lens s k l d e) (ps : 1.00722≤s)
    (pl : 0≤l) (hl : l≤1) (m : |e|≤0.43*l) :
    0.5003 < 0.84*|k| + 0.4997*l := by
  have p := f.pos
  have r : (1.00722:ℝ)^2≤s^2 := pow_le_pow_left₀ (by norm_num) ps 2
  have sz : 0.119*|e| ≤ |k| := by
    apply le_of_mul_le_mul_right _ p
    apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) p.le)
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
    have j : 0.119^2*s^2 ≤ s^2-1 := by linarith only [r]
    linarith only [energy f,mul_le_mul_of_nonneg_right j (sq_nonneg e)]
  have w : 0.925≤l := by
    apply le_of_sq_le_sq _ pl
    have g := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs] at g
    linarith only [g,f.last,r]
  have c : 0.12+3.55*(1-l)≤|e| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr hl),r,f.last,hl,w]
  linarith only [w,sz,c]

lemma stops (al : 0.4997≤a) (ah : a≤0.5003) (ph : 0.84≤h)
    (bl : 0.4997≤b) (bh : b≤0.5003)
    (pu : 0<u) (pv : 0<v) (low : y≤0.43*u) (high : q≤0.43*v) (ps : 1.00722≤s) :
    ¬ Route a h b x y u p q v s := by
  rintro ⟨k,l,d,e,f,g,t,w⟩
  unfold Inside at g t w
  dsimp only at g t w
  have hp : 0<h := by linarith only [ph]
  have pl : 0≤l := by apply nonneg_of_mul_nonneg_left _ hp;linarith only [g.1]
  have hl : l≤1 := by apply le_of_mul_le_mul_right _ hp;linarith only [g.2]
  have small : |e|≤0.43*l := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ pv
      linarith only [w.1,mul_le_mul_of_nonneg_left high pl]
    apply le_of_mul_le_mul_right _ pu
    linarith only [t.1,mul_le_mul_of_nonneg_left low pl]
  have z := lean_angle f ps pl hl small
  have k1 : a*l ≤ 1-b-k*h := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [g.2.1]
  have k2 : (1-a)*l ≤ b+k*h := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [g.2.2]
  rcases le_total 0 k with pk|pk
  · rw [abs_of_nonneg pk] at z
    linarith only [z,k1,mul_le_mul_of_nonneg_right al pl,bl,mul_le_mul_of_nonneg_left ph pk]
  rw [abs_of_nonpos pk] at z
  linarith only [z,k2,mul_le_mul_of_nonneg_right ah pl,bh,mul_le_mul_of_nonneg_left ph (neg_nonneg.mpr pk)]

theorem blocked (al : 0.4997≤a) (ah : a≤0.5003) (ph : 0.84≤h)
    (pu : 0<u) (pv : 0<v) (low : y≤0.43*u) (high : q≤0.43*v) (ps : 1.00722≤s) :
    ¬ Pinned a h x y u p q v s := by
  rintro (g|g)
  · exact stops al ah ph al ah pu pv low high ps g
  exact stops al ah ph (by linarith) (by linarith) pu pv low high ps g
#print axioms blocked
end Five.Core16
