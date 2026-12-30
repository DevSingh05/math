import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The shifted Fourier grid estimate in Missing.
The input bound is on all internal arithmetic progressions of a fixed step.
The word may have arbitrary complex entries. -/
namespace ShiftedGrid
open Finset
open scoped ComplexConjugate
noncomputable section

def poly (w : ℕ → ℂ) (R : ℕ) (z : ℂ) := ∑ n ∈ range R, w n * z^n

def term (w : ℕ → ℂ) (R v s : ℕ) : ℂ :=
  if s ≤ v ∧ v < s+R then w (v-s) else 0

def part (w : ℕ → ℂ) (R a h v : ℕ) : ℂ :=
  ∑ i ∈ range a, term w R v (i*h)

def wrapped (w : ℕ → ℂ) (R a h : ℕ) (u : ℂ) (b : ℕ) : ℂ :=
  part w R a h b + u * part w R a h (b+R)

def Cap (w : ℕ → ℂ) (R h : ℕ) (M : ℝ) : Prop :=
  ∀ b l : ℕ, (∀ j < l, b + j*h < R) → ‖∑ j ∈ range l, w (b+j*h)‖ ≤ M

variable {R a h : ℕ} {M : ℝ} {w : ℕ → ℂ}

/-- The terms contributing to one ordinary coefficient form a single
internal progression, including the possibility of no terms. -/
theorem part_bound (hw : Cap w R h M) (a v : ℕ) : ‖part w R a h v‖ ≤ M := by
  let s := (range a).filter fun i => i*h ≤ v ∧ v < i*h+R
  have hs : part w R a h v = ∑ i ∈ s, w (v - i*h) := by
    unfold part term s
    rw [sum_filter]
  rw [hs]
  by_cases ne : s.Nonempty
  · let lo := s.min' ne
    let hi := s.max' ne
    have hl : lo ∈ s := min'_mem _ _
    have hh : hi ∈ s := max'_mem _ _
    have mem (i : ℕ) : i ∈ s ↔ lo ≤ i ∧ i ≤ hi := by
      refine ⟨fun hi' => ⟨min'_le _ _ hi',le_max' _ _ hi'⟩, ?_⟩
      intro h'
      have x := Nat.mul_le_mul_right h h'.1
      have y := Nat.mul_le_mul_right h h'.2
      simp only [s, mem_filter, mem_range] at hh hl ⊢
      omega
    have hhi := (mem_filter.mp hh).2.1
    have hlo := (mem_filter.mp hl).2.2
    have cap := hw (v-hi*h) (hi-lo+1) (by
      intro j hj
      have := (mem hi).mp hh
      have eq : hi*h = (hi-j)*h+j*h := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have := Nat.mul_le_mul_right h (show lo ≤ hi-j by omega)
      omega)
    have e : ∑ i ∈ s, w (v-i*h) =
        ∑ j ∈ range (hi-lo+1), w (v-hi*h+j*h) := by
      apply sum_bij (fun i _ => hi-i)
      · intro i hi'
        rw [mem_range]
        have := (mem i).mp hi'
        omega
      · intro i hi' j hj' he
        have := (mem i).mp hi'
        have := (mem j).mp hj'
        omega
      · intro j hj
        rw [mem_range] at hj
        have := (mem hi).mp hh
        exact ⟨hi-j, (mem _).mpr (by omega), by omega⟩
      · intro i hi'
        have le := ((mem i).mp hi').2
        have eq : hi*h = (hi-i)*h+i*h := by rw [←Nat.add_mul,Nat.sub_add_cancel le]
        congr 1
        omega
    rwa [e]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    simpa using hw 0 0 (by simp)

theorem wrapped_bound (hw : Cap w R h M) (a b : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖wrapped w R a h u b‖ ≤ 2*M := by
  unfold wrapped
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hu,one_mul,two_mul]
  exact add_le_add (part_bound hw a b) (part_bound hw a (b+R))

/-- Translate one copy of a polynomial, folding degrees at R.
On the shifted grid the multiplier u is common to every fold. -/
theorem fold_one (w : ℕ → ℂ) {s : ℕ} (hs : s ≤ R) {z u : ℂ}
    (hz : z^R = u) :
    poly w R z * z^s = ∑ b ∈ range R,
      (term w R b s + u * term w R (b+R) s) * z^b := by
  unfold poly
  rw [sum_mul]
  apply sum_bij (fun n _ => if n+s < R then n+s else n+s-R)
  · intro n hn
    rw [mem_range] at hn ⊢
    split <;> omega
  · intro n hn m hm he
    rw [mem_range] at hn hm
    split_ifs at he <;> omega
  · intro b hb
    rw [mem_range] at hb
    by_cases h : s ≤ b
    · exact ⟨b-s,mem_range.mpr (by omega),by split <;> omega⟩
    · exact ⟨b+R-s,mem_range.mpr (by omega),by split <;> omega⟩
  · intro n hn
    rw [mem_range] at hn
    rw [mul_assoc,←pow_add]
    split
    · rw [term,term,if_pos (by omega),if_neg (by omega),Nat.add_sub_cancel,mul_zero,add_zero]
    · rw [term,term,if_neg (by omega),if_pos (by omega),zero_add,
        show n+s-R+R-s=n by omega, ←hz]
      have eq : z^(n+s) = z^(n+s-R)*z^R := by
        rw [←pow_add, Nat.sub_add_cancel (by omega)]
      rw [eq]
      ring

theorem product (w : ℕ → ℂ) (hsize : a*h ≤ R) {z u : ℂ} (hz : z^R = u) :
    poly w R z * (∑ i ∈ range a, z^(i*h)) =
      poly (wrapped w R a h u) R z := by
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range a, ∑ b ∈ range R,
        (term w R b (i*h) + u * term w R (b+R) (i*h)) * z^b :=
      sum_congr rfl fun i hi => fold_one w
        ((Nat.mul_le_mul_right h (mem_range.mp hi).le).trans hsize) hz
    _ = _ := by
      rw [sum_comm]
      unfold poly wrapped part
      apply sum_congr rfl
      intro b _
      rw [← sum_mul,sum_add_distrib,← mul_sum]

variable {u ω : ℂ}

theorem common_phase (hω : IsPrimitiveRoot ω R) (u : ℂ) (j : ℕ) :
    (u * ω^j)^R = u^R := by
  rw [mul_pow, ←pow_mul, Nat.mul_comm j, pow_mul, hω.pow_eq_one, one_pow, mul_one]

theorem orthogonality (hω : IsPrimitiveRoot ω R) (hu : ‖u‖ = 1)
    {b d : ℕ} (hb : b < R) (hd : d < R) :
    ∑ j ∈ range R, (u * ω^j)^b * conj ((u * ω^j)^d) =
      if b = d then (R : ℂ) else 0 := by
  have hunit := hω.norm'_eq_one (by omega)
  by_cases he : b = d
  · subst d
    simp only [Complex.mul_conj',norm_pow,norm_mul,hu,hunit]
    simp
  rw [if_neg he]
  let z := ω^b * conj (ω^d)
  have hone : z^R = 1 := by
    unfold z
    rw [mul_pow,←map_pow, ←pow_mul,Nat.mul_comm b,pow_mul,hω.pow_eq_one,
       ←pow_mul,Nat.mul_comm d,pow_mul,hω.pow_eq_one,one_pow,one_pow,map_one,mul_one]
  have hn : z ≠ 1 := by
    intro heq
    apply he
    apply hω.pow_inj hb hd
    have hconj : conj (ω^d) * ω^d = 1 := by
      rw [Complex.conj_mul',norm_pow,hunit]
      simp
    have e := congrArg (fun a : ℂ => a * ω^d) heq
    change ω^b * conj (ω^d) * ω^d = 1 * ω^d at e
    rwa [mul_assoc,hconj,mul_one,one_mul] at e
  have hzero : ∑ j ∈ range R, z^j = 0 := by
    have e := mul_geom_sum z R
    rw [hone,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn)
  calc
    _ = (u^b * conj (u^d)) * ∑ j ∈ range R, z^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have move (k : ℕ) : (ω^j)^k = (ω^k)^j := by
        rw [←pow_mul, Nat.mul_comm, pow_mul]
      rw [mul_pow, mul_pow, map_mul, move b, move d]
      unfold z
      rw [mul_pow,map_pow (starRingEnd ℂ) (ω^d)]
      ring
    _ = 0 := by rw [hzero,mul_zero]

theorem parseval (hω : IsPrimitiveRoot ω R) (hu : ‖u‖ = 1) (w : ℕ → ℂ) :
    ∑ j ∈ range R, ‖poly w R (u * ω^j)‖^2 =
      (R : ℝ) * ∑ b ∈ range R, ‖w b‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,←Complex.mul_conj']
  calc
    _ = ∑ j ∈ range R, ∑ b ∈ range R, ∑ d ∈ range R,
        w b * conj (w d) * ((u * ω^j)^b * conj ((u * ω^j)^d)) := by
      apply sum_congr rfl
      intro j _
      unfold poly
      rw [map_sum,sum_mul]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [sum_comm, sum_eq_single_of_mem b hb]
      · rw [←mul_sum,orthogonality hω hu (mem_range.mp hb) (mem_range.mp hb),if_pos rfl,mul_comm]
      · intro d hd hne
        rw [←mul_sum,orthogonality hω hu (mem_range.mp hb) (mem_range.mp hd),
          if_neg (Ne.symm hne),mul_zero]

theorem total_one (hr : 0 < R) (hω : IsPrimitiveRoot ω R) (hu : ‖u‖ = 1)
    (hw : ∀ n < R, ‖w n‖ = 1) :
    ∑ j ∈ range R, ‖poly w R (u * ω^j)‖^2 / (R:ℝ)^2 = 1 := by
  rw [←sum_div,parseval hω hu]
  have e : ∑ b ∈ range R, ‖w b‖^2 = (R:ℝ) := by
    calc
      _ = ∑ _b ∈ range R, (1:ℝ) := sum_congr rfl fun b hb => by rw [hw b (mem_range.mp hb),one_pow]
      _ = _ := by simp
  rw [e,←pow_two,div_self (by positivity)]

/-- Equation (wrap), for any unit shift u and any primitive R-th root. -/
theorem wrap (hr : 0 < R) (hω : IsPrimitiveRoot ω R) (hu : ‖u‖ = 1)
    (hw : Cap w R h M) (hsize : a*h ≤ R) :
    ∑ j ∈ range R, (‖poly w R (u * ω^j)‖^2 / (R:ℝ)^2) *
        ‖∑ i ∈ range a, (u * ω^j)^(i*h)‖^2 ≤ 4*M^2 := by
  have hunit : ‖u^R‖ = 1 := by rw [norm_pow,hu,one_pow]
  calc
    _ = (∑ j ∈ range R, ‖poly (wrapped w R a h (u^R)) R (u * ω^j)‖^2) / (R:ℝ)^2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      rw [←product w hsize (common_phase hω u j),norm_mul,mul_pow,div_mul_eq_mul_div]
    _ ≤ _ := by
      rw [parseval hω hu]
      apply (div_le_iff₀ (by positivity : 0 < (R:ℝ)^2)).mpr
      have hterm (b : ℕ) (_ : b ∈ range R) :
          ‖wrapped w R a h (u^R) b‖^2 ≤ (2*M)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (wrapped_bound hw a b hunit) 2
      have hs := sum_le_sum hterm
      rw [sum_const,card_range,nsmul_eq_mul] at hs
      exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R)).trans (by exact le_of_eq (by ring))

/-- The geometric sum is large at all points within the tested arc.
The small angle is a representative in radians of the h-fold phase. -/
theorem near_angle {x : ℝ} {z : ℂ}
    (hz : z^h = Complex.exp (Complex.I * (x : ℂ)))
    (hx : |(a:ℝ)*x| ≤ Real.pi) :
    2*(a:ℝ)/Real.pi ≤ ‖∑ i ∈ range a, z^(i*h)‖ := by
  have hp := Real.pi_pos
  simp_rw [pow_mul' z _ h,hz]
  by_cases h0 : x = 0
  · subst x
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_pow,sum_const,
      card_range,nsmul_eq_mul,mul_one,Complex.norm_natCast]
    rw [div_le_iff₀ hp]
    rw [mul_comm (2:ℝ) (a:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.pi_gt_three] : 2 ≤ Real.pi) (Nat.cast_nonneg a)
  let y := Complex.exp (Complex.I * (x:ℂ))
  have he : y^a = Complex.exp (Complex.I * (((a:ℝ)*x : ℝ):ℂ)) := by
    unfold y
    rw [←Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have ht : 2/Real.pi * |(a:ℝ)*x| ≤ ‖y^a-1‖ := by
    rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul (2:ℝ),abs_of_pos
      (show (0:ℝ) < 2 by norm_num)]
    have h := Real.mul_abs_le_abs_sin (x := (a:ℝ)*x/2) (by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      linarith)
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
    linarith only [h]
  rw [←geom_sum_mul, norm_mul, abs_mul,abs_of_nonneg (Nat.cast_nonneg a)] at ht
  have hy : ‖y-1‖ ≤ |x| := by
    rw [← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h0)
  calc
    _ = 2/Real.pi * ((a:ℝ)*|x|) := by ring
    _ ≤ _ := ht.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

/-- The complete shifted-grid mass estimate, with no limiting
distribution. S is any set of grid sites inside the h-th major arcs. -/
theorem weight (hr : 0 < R) (hω : IsPrimitiveRoot ω R) (hu : ‖u‖ = 1)
    (hw : Cap w R h M) (ha : 0 < a) (hsize : a*h ≤ R)
    (S : Finset ℕ) (hs : S ⊆ range R)
    (hphase : ∀ j ∈ S, ∃ x : ℝ, (u * ω^j)^h = Complex.exp (Complex.I * (x:ℂ))
                               ∧ |(a:ℝ)*x| ≤ Real.pi) :
    ∑ j ∈ S, ‖poly w R (u * ω^j)‖^2 / (R:ℝ)^2 ≤ Real.pi^2*M^2/(a:ℝ)^2 := by
  let p := fun j : ℕ => ‖poly w R (u * ω^j)‖^2 / (R:ℝ)^2
  let f := fun j : ℕ => ‖∑ i ∈ range a, (u * ω^j)^(i*h)‖
  have hlo (j : ℕ) (hj : j ∈ S) : 2*(a:ℝ)/Real.pi ≤ f j := by
    obtain ⟨x,e,hx⟩ := hphase j hj
    exact near_angle e hx
  have hl : (∑ j ∈ S, p j) * (2*(a:ℝ)/Real.pi)^2 ≤ 4*M^2 := by
    rw [sum_mul]
    calc
      _ ≤ ∑ j ∈ S, p j * (f j)^2 := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hlo j hj) 2)
          (by unfold p; positivity)
      _ ≤ ∑ j ∈ range R, p j * (f j)^2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold p; positivity)
      _ ≤ _ := wrap hr hω hu hw hsize
  apply (le_div_iff₀ (by positivity : 0 < (a:ℝ)^2)).mpr
  change (∑ j ∈ S, p j) * (a:ℝ)^2 ≤ _
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity : 0 < Real.pi^2)] at hl
  linarith only [hl]

def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem grid (θ : ℝ) (j R : ℕ) :
    phase θ * (Complex.exp (2 * Real.pi * Complex.I / (R:ℂ)))^j =
        phase (θ + j/(R:ℝ)) := by
  unfold phase
  rw [←Complex.exp_nat_mul, ←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tiny_phase (ha : 0 < a) {t : ℝ} {k : ℤ}
    (hd : |(h:ℝ)*t-k| ≤ 1 / (2*(a:ℝ))) :
    ∃ x : ℝ, (phase t)^h = Complex.exp (Complex.I * (x:ℂ))
                             ∧ |(a:ℝ)*x| ≤ Real.pi := by
  refine ⟨2*Real.pi*((h:ℝ)*t-k), ?_, ?_⟩
  · unfold phase
    rw [←Complex.exp_nat_mul]
    have e := Complex.exp_int_mul_two_pi_mul_I k
    calc
      _ = Complex.exp (Complex.I * ((2*Real.pi*((h:ℝ)*t-k):ℝ):ℂ)) *
           Complex.exp ((k:ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [←Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = _ := by rw [e,mul_one]
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg a),abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(a:ℝ))).mp hd
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

/-- Direct form for frequencies θ + j/R whose h-fold multiples
are within 1/(2a) of an integer. -/
theorem major_arcs (hr : 0 < R) (θ : ℝ) (hw : Cap w R h M)
    (ha : 0 < a) (hsize : a*h ≤ R) (S : Finset ℕ) (hs : S ⊆ range R)
    (hclose : ∀ j ∈ S, ∃ k : ℤ, |(h:ℝ)*(θ+j/(R:ℝ))-k| ≤ 1/(2*(a:ℝ))) :
    ∑ j ∈ S, ‖poly w R (phase (θ+j/(R:ℝ)))‖^2 / (R:ℝ)^2 ≤
        Real.pi^2*M^2/(a:ℝ)^2 := by
  have hω := Complex.isPrimitiveRoot_exp R hr.ne'
  simp_rw [← grid]
  apply weight hr hω (phase_norm θ) hw ha hsize S hs
  intro j hj
  obtain ⟨k,hk⟩ := hclose j hj
  rw [grid]
  exact tiny_phase ha hk

#print axioms part_bound
#print axioms wrapped_bound
#print axioms fold_one
#print axioms product
#print axioms common_phase
#print axioms orthogonality
#print axioms parseval
#print axioms total_one
#print axioms wrap
#print axioms near_angle
#print axioms weight
#print axioms phase_norm
#print axioms grid
#print axioms tiny_phase
#print axioms major_arcs
end
end ShiftedGrid
