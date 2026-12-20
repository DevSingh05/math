import Mathlib

/-! Final integer inequalities in the four-unit comparison.
The coefficient identities and the reduction to these inequalities are written proofs.
Use twice the main coefficient to avoid dividing integers by two. -/
namespace FiveLabels

set_option maxHeartbeats 900000 in
theorem final_obstruction
    (k f B D q R H o g V W : ℤ)
    (hk : 4 ≤ k) (hf : f ≠ 0)
    (hq : 0 ≤ q ∧ q ≤ 1) (ho : 0 ≤ o) (hg : 0 ≤ g ∧ g ≤ 1)
    (hV : 0 ≤ V ∧ V ≤ 1) (hW : 0 ≤ W ∧ W ≤ 1)
    (hD : k*(k-1)-2+2*k*g ≤ 2*D)
    (hR : -5+q ≤ R ∧ R ≤ 4+q)
    (h4 : k = 4 → -4+q ≤ R ∧ R ≤ 3+q)
    (he : D*f+B*(V-W)=R)
    (hH : -3-q ≤ H ∧ H ≤ 5-q)
    (left : V = 1 → k*(k-1)+2 ≤ 2*D ∧ H=k*B+(k-1)*f)
    (right : W = 1 → V = 0 → ∃ L : ℤ, 1-g ≤ L ∧ H=(k+o)*B+L*f) :
    False := by
  have hkg : 4*g ≤ k*g := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hg.1]
  have hd : 5+4*g ≤ D := by nlinarith
  have hlarge : 5 ≤ k → 9+4*g ≤ D := by intro h; nlinarith
  have hgap : -D < R ∧ R < D := by
    by_cases e : k = 4
    · specialize h4 e
      omega
    · specialize hlarge (by omega)
      omega
  have hsign : (1 ≤ f ∧ R < D*f) ∨ (f ≤ -1 ∧ D*f < R) := by
    by_cases e : 1 ≤ f
    · left; refine ⟨e, ?_⟩; nlinarith
    · right; have h : f ≤ -1 := by exact Int.le_sub_one_of_lt (lt_of_le_of_ne (Int.le_of_lt_add_one (lt_of_not_ge e)) hf)
      refine ⟨h, ?_⟩; nlinarith
  have hne : V ≠ W := by
    intro e
    rw [e, sub_self, mul_zero, add_zero] at he
    omega
  by_cases v : V = 1
  · have w : W = 0 := by omega
    rw [v,w,sub_zero,mul_one] at he
    obtain ⟨hd',eq⟩ := left v
    have hwide : D-3 ≥ R ∧ R ≥ -D+3 := by
      by_cases e : k = 4
      · specialize h4 e
        rw [e] at hd'
        omega
      · specialize hlarge (by omega)
        omega
    rcases hsign with ⟨p,_⟩ | ⟨p,_⟩
    · have b : B ≤ -2-f := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left b (by omega : 0 ≤ k)]
    · have b : 2-f ≤ B := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left b (by omega : 0 ≤ k)]
  · have w : W = 1 := by omega
    have v0 : V = 0 := by omega
    rw [v0,w,zero_sub,mul_neg,mul_one] at he
    obtain ⟨L,hl,eq⟩ := right w v0
    have hL : 0 ≤ L := by omega
    rcases hsign with ⟨p,t⟩ | ⟨p,t⟩
    · have b : B ≥ 1 := by omega
      have b1 : B = 1 := by
        by_contra e
        have b2 : 2 ≤ B := by omega
        nlinarith [mul_nonneg hL (by omega : 0 ≤ f)]
      have g0 : g = 0 := by nlinarith
      have k4 : k = 4 := by
        by_contra e
        specialize hlarge (by omega)
        nlinarith
      specialize h4 k4
      have q1 : q = 1 := by nlinarith
      nlinarith
    · have b : B ≤ -1 := by omega
      have b1 : B = -1 := by
        by_contra e
        have b2 : B ≤ -2 := by omega
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hL (by omega : f ≤ 0)]
      have g0 : g = 0 := by nlinarith
      nlinarith

#print axioms final_obstruction
end FiveLabels
