import Chord12Ball
/-! Move one point radially to flatten the four-point base. Keep
99 percent of the available inradius and charge the actual coefficient
ratio of the affine dependence. -/
noncomputable section
namespace Five.Chord12
open Tetra FourVertex Metric Five.Bracket Meter Five.Padding
set_option maxHeartbeats 3200000
variable {P : Solid} {i j : Vertex} {c : Space} {d ρ R : ℝ}
theorem move_bound (x y z : Space) (l : dist x z ≤ 1) (h : dist y z ≤ 1)
    (bound : |d| ≤ 4.01*ρ) (p : 0 < 1+d) :
    dist (normal y (1+d)⁻¹ x) z ≤ (1+d)⁻¹*(1+4.01*ρ) := by
  have e : normal y (1+d)⁻¹ x-z =
      (1+d)⁻¹ • ((x-z)+d • (y-z)) := by
    apply (smul_right_injective Space p.ne')
    dsimp only
    rw [smul_inv_smul₀ p.ne',normal,smul_sub,smul_add,smul_inv_smul₀ p.ne',
      add_smul,add_smul,one_smul,one_smul,smul_sub]
    abel
  rw [dist_eq_norm,e,norm_smul_of_nonneg (inv_pos.mpr p).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr p).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,←dist_eq_norm,←dist_eq_norm]
  exact add_le_add l ((mul_le_of_le_one_right (abs_nonneg _) h).trans bound)

theorem thin_transfer {P : Solid} {i j : Vertex} {c : Space} {d ρ R : ℝ}
    (range : ∀ k, ‖P k‖ ≤ 1) (diam : ∀ k l, dist (P k) (P l) ≤ 1)
    (ball : closedBall c R ⊆ hull P) (rp : 0<R) (ne : i ≠ j)
    (flat : ∀ k, k≠i → k≠j → P k 2=0) (z : P i 2+d*P j 2=0)
    (bound : |d| ≤ 4.01*ρ) (small : ρ ≤ 1/100000) :
    ∃ Q : Solid, ∃ v : Space, (∀ k, ‖Q k‖ ≤ 1) ∧
      (∀ k l, dist (Q k) (Q l) ≤ 1) ∧ closedBall v (99*R/100) ⊆ hull Q ∧
      (∀ k, k≠j → Q k 2=0) ∧
      (∀ s : ℝ, 0<s → s*(1+4.02*ρ)<number (hull Q) → s<number (hull P)) := by
  have pos : 0 ≤ ρ := by linarith only [bound,abs_nonneg d]
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have pd : 0 < 1+d := by linarith only [lo,small]
  have pr : 0 < 1+4.01*ρ := by positivity
  let a := (1+d)⁻¹
  let k := (1+d)/(1+4.01*ρ)
  let u := min a 1
  let v := max a 1
  have ap : 0 < a := inv_pos.mpr pd
  have kp : 0 < k := div_pos pd pr
  have up : 0 < u := lt_min ap zero_lt_one
  have vp : 0 < v := lt_max_of_lt_left ap
  have av : a ≤ v := le_max_left _ _
  have unit : 1 ≤ v := le_max_right _ _
  have eq : k*a*(1+4.01*ρ) = 1 := by unfold k a;field_simp
  have wide : 1 ≤ a*(1+4.01*ρ) := by
    unfold a
    rw [← div_eq_inv_mul,le_div_iff₀ pd];linarith only [hi]
  have rad : 99/100 ≤ k*u := by
    unfold u
    rw [mul_min_of_nonneg _ _ kp.le]
    apply le_min
    · apply le_of_mul_le_mul_right _ pr
      rw [eq];linarith only [small]
    · rw [mul_one,show k=_ from rfl,le_div_iff₀ pr]
      linarith only [lo,small]
  have fac : v ≤ (1+4.02*ρ)*u := by
    unfold u v
    rcases le_total a 1 with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
      exact wide.trans (mul_le_mul_of_nonneg_left (by linarith only [pos]) ap.le)
    · rw [max_eq_left h,min_eq_right h,mul_one]
      unfold a
      rw [inv_le_iff_one_le_mul₀ pd]
      nlinarith only [mul_le_mul_of_nonneg_right lo (show 0≤1+4.02*ρ by positivity),
        pos,mul_le_mul_of_nonneg_left small pos]
  let S := moveOne P i j a
  let Q : Solid := fun t => k • S t
  have left : dil (P j) u (hull P) ⊆ hull S := Padding.lower ne up (min_le_left _ _) (min_le_right _ _)
  have right : hull S ⊆ dil (P j) v (hull P) := Padding.upper ap av unit
  have full : Full P := ⟨c,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ rp) ball)⟩
  have f := inflate up full left
  have w (t : Vertex) (y : Space) (p : dist (P t) y ≤ 1) (q : dist (P j) y ≤ 1) :
      dist (S t) y ≤ a*(1+4.01*ρ) := by
    unfold S moveOne
    by_cases b : t=i
    · subst t; rw [ite_eq_left rfl];exact move_bound _ _ _ p q bound pd
    · rw [ite_eq_right b];exact p.trans wide
  have un : k*(a*(1+4.01*ρ))=1 := by rw [←mul_assoc,eq]
  refine ⟨Q,normal 0 k (normal (P j) u c),?_,?_,?_,?_,?_⟩
  · intro t
    have t0 := w t 0 (by simpa using range t) (by simpa using range j)
    rw [dist_zero_right] at t0
    rw [show Q t = _ from rfl,norm_smul_of_nonneg kp.le]
    exact (mul_le_mul_of_nonneg_left t0 kp.le).trans_eq un
  · intro t l
    rw [show Q t = _ from rfl,show Q l = _ from rfl,dist_smul₀,Real.norm_eq_abs,abs_of_pos kp]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ kp.le) un.le
    by_cases e : t=i
    · by_cases e' : l=i
      · rw [e,e',dist_self];exact zero_le_one.trans wide
      · rw [show S l=P l by simp [S,moveOne,e']]
        exact w t _ (diam _ _) (diam _ _)
    · rw [dist_comm,show S t=P t by simp [S,moveOne,e]]
      exact w l _ (diam _ _) (diam _ _)
  · have bs := (scaleBall (z:=P j) ball up).trans left
    have bu := scaleBall (z:=0) bs kp
    rw [show Q = _ from rfl,shrinkHull]
    apply Set.Subset.trans _ bu
    exact closedBall_subset_closedBall (by linarith only [mul_le_mul_of_nonneg_right rad rp.le])
  · intro t tj
    change k * S t 2 = 0
    by_cases e : t=i
    · subst t
      have zero : S i 2 = 0 := by
        have r : P j 2+a*(P i 2-P j 2)=0 := by
          unfold a
          field_simp;linarith only [z]
        rw [show S i = normal (P j) a (P i) by simp [S,moveOne]]
        exact r
      rw [zero,mul_zero]
    · rw [show S t=P t by simp [S,moveOne,e],flat t e tj,mul_zero]
  · intro s ps test
    rw [show Q = _ from rfl,shrinkHull,Bracket.inv kp.ne'] at test
    have g := ceiling full f up vp left right
    by_contra! bad
    have k1 := mul_le_mul_of_nonneg_right bad vp.le
    have k2 := mul_le_mul_of_nonneg_left fac ps.le
    linarith only [k1,k2,(lt_div_iff₀ up).mp (test.trans_le g)]
#print axioms thin_transfer
end Five.Chord12
