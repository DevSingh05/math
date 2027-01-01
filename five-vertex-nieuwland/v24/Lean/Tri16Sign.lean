import Passage15
/-! A comparison with two signed radical terms using polynomial inequalities.
Squaring without the sign checks can reverse the answer. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Real
set_option maxHeartbeats 4500000
set_option maxRecDepth 27000

def signed {K : Type} [CommRing K] [LinearOrder K] (b d r : K) :=
  (0≤r ∧ b≤0) ∨ (0≤r ∧ b^2*d ≤ r^2) ∨ (b≤0 ∧ r^2 ≤ b^2*d)

def nonpos {K : Type} [CommRing K] [LinearOrder K] (a b n d : K) :=
  (a≤0 ∧ b≤0) ∨ (a≤0 ∧ b^2*d≤a^2*n) ∨ (b≤0 ∧ a^2*n≤b^2*d)

def compare {K : Type} [CommRing K] [LinearOrder K] (a b n d w : K) :=
  nonpos a b n d ∨ signed (2*a*b) (n*d) (w-(a^2*n+b^2*d))

lemma signed_iff {b d r : ℝ} (p : 0<d) :
    signed b (d^2) r ↔ b*d ≤ r := by
  have e : b^2*d^2=(b*d)^2 := (mul_pow b d 2).symm
  rw [signed,e]
  constructor
  · rintro (⟨u,t⟩|⟨u,t⟩|⟨u,t⟩)
    · exact (mul_nonpos_of_nonpos_of_nonneg t p.le).trans u
    · exact le_of_sq_le_sq t u
    apply neg_le_neg_iff.mp
    apply le_of_sq_le_sq _ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg u p.le))
    simpa only [neg_sq] using t
  intro h
  rcases le_total 0 r with l|l
  · rcases le_total b 0 with j|j
    · exact Or.inl ⟨l,j⟩
    exact Or.inr (Or.inl ⟨l,pow_le_pow_left₀ (mul_nonneg j p.le) h 2⟩)
  have t : b≤0 := le_of_mul_le_mul_right (by rw [zero_mul];exact h.trans l) p
  have f := pow_le_pow_left₀ (neg_nonneg.mpr l) (neg_le_neg h) 2
  rw [neg_sq,neg_sq] at f
  exact Or.inr (Or.inr ⟨t,f⟩)

lemma nonpos_iff {a b n d : ℝ} (p : 0<n) (q : 0<d) :
    nonpos a b (n^2) (d^2) ↔ a*n+b*d≤0 := by
  have u : 0≤ -(a*n) ↔ a≤0 := by
    rw [neg_nonneg]
    exact ⟨fun v => le_of_mul_le_mul_right (by rw [zero_mul];exact v) p,
      fun v => mul_nonpos_of_nonpos_of_nonneg v p.le⟩
  have v := signed_iff (r:= -(a*n)) (b:=b) q
  rw [signed,neg_sq,mul_pow,u] at v
  rw [nonpos,v];constructor <;> intro h <;> linarith only [h]

theorem compare_iff {a b n d w : ℝ} (p : 0<n) (q : 0<d) (k : 0≤w) :
    compare a b (n^2) (d^2) (w^2) ↔ a*n+b*d ≤ w := by
  rw [compare,nonpos_iff p q,←mul_pow,signed_iff (mul_pos p q)]
  have g : 2*a*b*(n*d) ≤ w^2-(a^2*n^2+b^2*d^2) ↔ (a*n+b*d)^2 ≤ w^2 :=
    by constructor <;> intro t <;> linarith only [t]
  rw [g]
  constructor
  · rintro (l|l)
    · exact l.trans k
    exact le_of_sq_le_sq l k
  intro l
  rcases le_total (a*n+b*d) 0 with h|h
  · exact Or.inl h
  exact Or.inr (pow_le_pow_left₀ h l 2)

theorem rational (a b n d w : ℚ) :
    compare (a:ℝ) (b:ℝ) (n:ℝ) (d:ℝ) (w:ℝ) ↔ compare a b n d w := by
  unfold compare signed nonpos
  norm_cast
#print axioms compare_iff
#print axioms rational
end Five.Tri16
