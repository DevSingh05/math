import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

/-! Finite arithmetic for the stable height decoder.
The grid may be any finite additive group in the transport estimate. -/
namespace HeightReadout
open Finset
noncomputable section

theorem top_multiple {D d : ℕ} (h : 0 < d) (hd : d ≤ D) :
    ∃ k : ℕ, 0 < k ∧ D < 2*(k*d) ∧ k*d ≤ D := by
  refine ⟨D/d, Nat.div_pos hd h, ?_, Nat.div_mul_le_self D d⟩
  have a := Nat.lt_mul_div_succ D h
  have b := Nat.mul_le_mul_right d (Nat.div_pos hd h)
  rw [mul_add, mul_one, mul_comm d] at a
  omega

theorem top_grid {p d D : ℕ} {z : ℂ} (h : 0 < d) (hd : d ≤ D)
    (hp : p < d) (hz : z ^ d = 1) :
    ∃ k : ℕ, D < 2*(k*d) ∧ k*d ≤ D ∧ k*p < k*d ∧ z^(k*d) = 1 := by
  obtain ⟨k,hk,a,b⟩ := top_multiple h hd
  refine ⟨k,a,b,Nat.mul_lt_mul_of_pos_left hp hk,?_⟩
  rw [Nat.mul_comm k d,pow_mul,hz,one_pow]

def evalRow (H : ℕ → ℂ) (d t : ℕ) (z : ℂ) :=
  ∑ r ∈ range d, H (t+r) * z^r

theorem walk_step (H x : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (t : ℕ)
    (z : ℂ) (hz : z^d = 1) (step : ∀ i, H (i+d) = H i + x i) :
    z * evalRow H d (t+1) z = evalRow H d t z + x t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold evalRow
  rw [sum_range_succ _ m,sum_range_succ' (fun r => H (t+r)*z^r) m,mul_add,mul_sum]
  have e (r : ℕ) : z * (H (t + 1 + r) * z ^ r) = H (t + (r+1)) * z^(r+1) := by
    rw [show t+1+r = t+(r+1) by omega,pow_succ]
    ring
  simp_rw [e]
  rw [hz,step t,pow_zero,Nat.add_zero]
  ring

theorem read_two_cuts (H x : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    (z : ℂ) (hz : z^d = 1) (step : ∀ i, H (i+d) = H i + x i) (n : ℕ) :
    ∑ t ∈ range n, x t * z^t = z^n * evalRow H d n z - evalRow H d 0 z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ,mul_assoc,walk_step H x hd n z hz step]
    ring

theorem path_oscillation (g : ℕ → ℂ) {r w : ℕ} (hr : r ≤ w) :
    ‖g r - g 0‖^2 ≤ w * ∑ i ∈ range w, ‖g (i+1)-g i‖^2 := by
  let f := fun i => ‖g (i+1)-g i‖
  have b : ‖g r - g 0‖ ≤ ∑ i ∈ range w, f i := by
    rw [← sum_range_sub g r]
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono hr) (fun _ _ _ => norm_nonneg _))
  have a := sq_sum_le_card_mul_sum_sq (s := range w) (f := f)
  rw [card_range] at a
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans a

theorem shift_energy {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℂ) (u : G) (i : ℕ) :
    (∑ k : G, ‖F (k+(i+1) • u) - F (k+i • u)‖^2)
        = ∑ k : G, ‖F (k+u)-F k‖^2 := by
  simpa only [succ_nsmul, ← add_assoc, Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight (i • u)) (fun k => ‖F (k+u)-F k‖^2)

theorem transport {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℂ) (u : G) (w : ℕ) (p : G → G)
    (short : ∀ k, ∃ i ≤ w, p k = k+i • u ∨ p k = k+i • (-u)) :
    (∑ k, ‖F (p k)-F k‖^2) ≤ 2*(w:ℝ)^2 * ∑ k, ‖F (k+u)-F k‖^2 := by
  let cost (k v : G) := (w:ℝ)*∑ i ∈ range w, ‖F (k+(i+1) • v) - F (k+i • v)‖^2
  have h (k v : G) {r : ℕ} (hr : r ≤ w) :
      ‖F (k+r • v)-F k‖^2 ≤ cost k v := by
    simpa [cost] using path_oscillation (fun i => F (k+i • v)) hr
  have total (v : G) : (∑ k, cost k v) =
      (w:ℝ)^2 * ∑ k, ‖F (k+v)-F k‖^2 := by
    unfold cost
    rw [←mul_sum,sum_comm]
    simp_rw [shift_energy]
    simp [pow_two,mul_assoc]
  have neg : (∑ k : G, ‖F (k+-u)-F k‖^2) = ∑ k, ‖F (k+u)-F k‖^2 := by
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun k => ‖F (k+-u)-F k‖^2)]
    apply sum_congr rfl
    intro k _
    simp [norm_sub_rev]
  have bound : (∑ k, ‖F (p k)-F k‖^2) ≤ ∑ k, (cost k u + cost k (-u)) := by
    apply sum_le_sum
    intro k _
    obtain ⟨r,hr,e|e⟩ := short k
    · rw [e]
      exact (h k u hr).trans (le_add_of_nonneg_right (by unfold cost; positivity))
    · rw [e]
      exact (h k (-u) hr).trans (le_add_of_nonneg_left (by unfold cost; positivity))
  rw [sum_add_distrib,total,total,neg] at bound
  linarith

/-- Each supplier appears at most B times in the good set. -/
theorem sample_reuse {G A : Type*} [Fintype A] [DecidableEq A]
    (good : Finset G) (p : G → A) (F : A → ℂ) (B : ℕ)
    (h : ∀ a, (good.filter fun i => p i = a).card ≤ B) :
    ∑ i ∈ good, ‖F (p i)‖^2 ≤ B * ∑ a, ‖F a‖^2 := by
  rw [←sum_fiberwise good p (fun i => ‖F (p i)‖^2), mul_sum]
  refine sum_le_sum fun a _ => ?_
  calc
    _ = ∑ _i ∈ good.filter (fun i => p i = a), ‖F a‖^2 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h a) (sq_nonneg _)

theorem two_inputs (v u z : ℂ) (hz : ‖z‖ = 1) :
    ‖z*v-u‖^2 ≤ 2*(‖v‖^2+‖u‖^2) := by
  have h := norm_sub_le (z*v) u
  rw [norm_mul,hz,one_mul] at h
  nlinarith [sq_nonneg (‖v‖-‖u‖),pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- Every bad grid point lies on an arc in this cover. The inputs
are the pointwise geometric-sum estimate and the total cost per arc. -/
theorem bad_mass {G A : Type*} [Fintype G] (bad : Finset G) (arcs : Finset A)
    (F : G → ℂ) (K : A → G → ℂ) (cost : A → ℝ) (B : ℝ)
    (cover : ∀ k ∈ bad, ∃ a ∈ arcs, B ≤ ‖K a k‖^2)
    (upper : ∀ a ∈ arcs, ∑ k, ‖F k * K a k‖^2 ≤ cost a) :
    B * ∑ k ∈ bad, ‖F k‖^2 ≤ ∑ a ∈ arcs, cost a := by
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ bad, ∑ a ∈ arcs, ‖F k * K a k‖^2 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨a,ha,he⟩ := cover k hk
      apply le_trans _ (single_le_sum (f := fun a => ‖F k*K a k‖^2)
                       (fun _ _ => sq_nonneg _) ha)
      rw [norm_mul,mul_pow,mul_comm B]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun a ha => (sum_le_univ_sum_of_nonneg
        (fun k => sq_nonneg ‖F k * K a k‖)).trans (upper a ha)

/-- Combination of transport with the error from missing samples. -/
theorem decode {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : G → ℂ) (u : G) (w : ℕ) (p : G → G) (bad : Finset G)
    (short : ∀ k, ∃ i ≤ w, p k = k+i • u ∨ p k = k+i • (-u)) :
    (∑ k, ‖(if k ∈ bad then 0 else F (p k))-F k‖^2) ≤
    2*(w:ℝ)^2 * (∑ k, ‖F (k+u)-F k‖^2) + ∑ k ∈ bad, ‖F k‖^2 := by
  have h : (∑ k, ‖(if k ∈ bad then 0 else F (p k))-F k‖^2) ≤
      ∑ k, (‖F (p k)-F k‖^2 + if k ∈ bad then ‖F k‖^2 else 0) := by
    apply sum_le_sum
    intro k _
    by_cases hk : k ∈ bad
    · simp [hk]
    · simp [hk]
  rw [sum_add_distrib,←sum_filter] at h
  have e : univ.filter (fun k => k ∈ bad) = bad := by ext; simp
  rw [e] at h
  exact h.trans (add_le_add (transport F u w p short) le_rfl)

theorem thin_address {D W q j : ℕ} (hD : 2*W ≤ D) (hq : q ≤ W)
    (hj : j < q) : D-W < D-j ∧ D-j ≤ D ∧ D ≤ 2*(D-j) := by omega

theorem scaled_lag {S D M J s k t : ℕ} (h : S ≤ s) (hh : s ≤ 2*S)
    (hk : 1 ≤ k) (hk' : k ≤ J)
    (lo : D ≤ 4*J*M*S*t) (hi : 2*J*M*S*t ≤ D) :
    D ≤ 4*J*M*(s*k*t) ∧ M*(s*k*t) ≤ D := by
  constructor
  · refine lo.trans ?_
    rw [mul_assoc (4*J*M) S t]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (h.trans (Nat.le_mul_of_pos_right _ hk))
  · apply le_trans _ hi
    calc
      _ ≤ M*(2*S*J*t) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hk'))
      _ = _ := by ring

theorem pair_frequency {J p δ z : ℝ} (hj : 4 ≤ J*δ)
    (hJ : 0 ≤ J) (hp : δ ≤ p)
    (second : (J*p)^2-J*p ≤ J^2*z) : δ^2/2 ≤ z := by
  have jp : 4 ≤ J*p := hj.trans (mul_le_mul_of_nonneg_left hp hJ)
  have hj' : 0 < J := by
    rcases hJ.eq_or_lt with e|e
    · rw [←e,zero_mul] at hj
      norm_num at hj
    · exact e
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj')
  have e : (J*δ)^2 ≤ (J*p)^2 :=
    pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_left hp hJ) _
  nlinarith [mul_nonneg (show 0 ≤ J*p by linarith) (show 0 ≤ J*p-2 by linarith)]

/-- The two budgets after combining all terms using the same input
and taking an upper bound on the norm contributed by that input. -/
theorem one_budget {J : Type*} [Fintype J] (w x : J → ℝ) (K : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hk : ∑ j, w j ≤ K) :
    (∑ j, w j*x j)^2 ≤ K*(∑ j, w j*(x j)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt (w j))
      (fun j => Real.sqrt (w j) * x j)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hk
    (sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)))

theorem both_budgets {I J : Type*} [Fintype I] [Fintype J]
    (a : I → J → ℝ) (x : J → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ i j, 0 ≤ a i j) (rows : ∀ i, ∑ j, a i j ≤ K)
    (cols : ∀ j, ∑ i, a i j ≤ K) :
    (∑ i, (∑ j, a i j*x j)^2) ≤ K^2*(∑ j, (x j)^2) := by
  apply (sum_le_sum (s := univ) fun i _ => one_budget (a i) x K (ha i) (rows i)).trans
  rw [←mul_sum, sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)

/-- Frequency separation after the common denominator Q is cleared.
The metric triangle inequality is supplied at the chosen frequencies. -/
theorem disjoint_resonance {Q D A M z u v : ℝ} (hq : 0 < Q)
    (target : z ≤ M/D) (separated : Q*(A+M)/D < u)
    (triangle : u ≤ Q*v + Q*z) : A/D < v := by
  apply (mul_lt_mul_iff_right₀ hq).mp
  have := mul_le_mul_of_nonneg_left target hq.le
  rw [mul_div_assoc,add_div] at separated
  linarith

theorem norm_loss {Z B L : ℝ} (hz : 0 < Z)
    (inner : Z/2 ≤ B) (cs : B^2 ≤ Z*L) : Z/4 ≤ L := by
  apply le_of_mul_le_mul_left _ hz
  nlinarith [pow_le_pow_left₀ (show 0 ≤ Z/2 by linarith) inner 2]

theorem positive_proportion {N high low average cap : ℝ} (hn : 0 < N)
    (ha : 0 < cap) (h : N*average ≤ high*cap + N*low) :
    (average-low)/cap ≤ high/N := by
  rw [div_le_div_iff₀ ha hn]
  linarith

theorem prediction_error {loss threshold prob energy : ℝ}
    (h1 : loss ≤ threshold + energy*prob) (h2 : threshold ≤ loss/2)
    (hp : 0 < energy) : loss/(2*energy) ≤ prob := by
  apply (div_le_iff₀ (by positivity : 0 < 2*energy)).mpr
  linarith

theorem lift_error {error M W n m D ε : ℝ}
    (hW : 0 < W) (hn : 0 < n) (hm : 0 < m)
    (h : error ≤ 16*M/(m*W*n) * (2*ε^2*m*D*W^2)) :
    error ≤ 32*M*ε^2*(D*W/n) := by
  apply h.trans
  exact le_of_eq (by field_simp; ring)

theorem aggregate {I : Type*} [Fintype I]
    (u : I → ℝ) (B : ℝ) (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ B) :
    (∑ i, (u i)^2) ≤ B * ∑ i, u i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hb i) (hu i)

#print axioms positive_proportion
#print axioms prediction_error
#print axioms lift_error
#print axioms aggregate

#print axioms one_budget
#print axioms both_budgets
#print axioms disjoint_resonance
#print axioms norm_loss

#print axioms sample_reuse
#print axioms two_inputs
#print axioms bad_mass
#print axioms decode
#print axioms thin_address
#print axioms scaled_lag
#print axioms pair_frequency

#print axioms top_multiple
#print axioms top_grid
#print axioms walk_step
#print axioms read_two_cuts
#print axioms path_oscillation
#print axioms shift_energy
#print axioms transport

end
end HeightReadout
