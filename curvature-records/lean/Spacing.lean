import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessity of the spacing conditions

M is the matrix difference in a common parallel frame. Y is the normalized
record at the sample times, including the sample-dependent rotations.
The exponent p in the derivative estimate represents a-4. The scale of M
is then t^(p+1). A fixed norm comparison factor can be included in Y.
-/

noncomputable section
namespace HorizonTrace.Spacing

variable {t : ℕ → ℝ}

def Separated (t : ℕ → ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i, t (i+1) ≤ ρ * t i

def Occupancy (t : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ S : Finset ℕ, (∀ i ∈ S, s ≤ t i ∧ t i ≤ 2*s) → S.card ≤ K

def BoundedOctaves (t : ℕ → ℝ) : Prop := ∃ K : ℕ, Occupancy t K

/-- Only finite subsets of each octave are needed. Use a lattice of
relative mesh η and take the latest time in each nonempty bin. -/
theorem of_neighborhood {η : ℝ} (he : 0 < η) (K : ℕ)
    (hl : ∀ i (S : Finset ℕ), (∀ j ∈ S, t j ≤ t i ∧ t i - t j ≤ η * t i) → S.card ≤ K) :
    BoundedOctaves t := by
  let N := ⌊(2 : ℝ)/η⌋₊ + 1
  refine ⟨K * (Finset.range N).card, ?_⟩
  intro s hs S hS
  let f := fun i => ⌊t i / (η*s)⌋₊
  have hd := mul_pos he hs
  have hf : ∀ i ∈ S, f i ∈ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_div_iff₀ hd he]
    nlinarith [mul_le_mul_of_nonneg_right (hS i hi).2 he.le]
  apply Finset.card_le_mul_card_image_of_maps_to hf
  intro b _
  let T := S.filter fun i => f i = b
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,hmax⟩ := T.exists_max_image t hT
    apply hl i
    intro j hj
    refine ⟨hmax j hj,?_⟩
    obtain ⟨hi',hfi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj',hfj⟩ := Finset.mem_filter.mp hj
    have htj : 0 ≤ t j := hs.le.trans (hS j hj').1
    have hu : t i / (η*s) < (f i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv : (f j : ℝ) ≤ t j / (η*s) := Nat.floor_le (div_nonneg htj hd.le)
    rw [hfi,← hfj] at hu
    have h : t i / (η*s) < t j / (η*s) + 1 := hu.trans_le (by linarith)
    rw [← sub_lt_iff_lt_add',← sub_div,div_lt_iff₀ hd,one_mul] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left (hS i hi').1 he.le)
  · change T.card ≤ K
    rw [Finset.not_nonempty_iff_eq_empty.mp hT,Finset.card_empty]
    exact Nat.zero_le _

theorem separated_octaves (ht : ∀ i, 0 < t i) (h : Separated t) : BoundedOctaves t := by
  obtain ⟨ρ,_,hr,hs⟩ := h
  have hm : StrictAnti t := strictAnti_nat_of_succ_lt fun i =>
    (hs i).trans_lt (mul_lt_of_lt_one_left (ht i) hr)
  apply of_neighborhood (show 0 < (1 - ρ)/2 by linarith) 1
  intro i S hS
  have key (j : ℕ) (hj : j ∈ S) : j = i := by
    obtain ⟨hu,hv⟩ := hS j hj
    have hij : i ≤ j := le_of_not_gt (fun hji => hu.not_gt (hm hji))
    by_contra hne
    have h' : t j ≤ ρ * t i := (hm.antitone (show i+1 ≤ j by omega)).trans (hs i)
    nlinarith [mul_pos (sub_pos.mpr hr) (ht i)]
  exact Finset.card_le_one.mpr fun j hj k hk => (key j hj).trans (key k hk).symm

#print axioms of_neighborhood
#print axioms separated_octaves
end HorizonTrace.Spacing

namespace HorizonTrace.Spacing
variable {t : ℕ → ℝ} {K : ℕ}

/-- The age weights for a cutoff of depth proportional to s.
Split at twice the least time in the finite set, which gives strict descent
even if the first octave above s is empty. -/
theorem Occupancy.inverse_sum (ho : Occupancy t K) {p : ℕ} (hp : 0 < p)
    (S : Finset ℕ) (s : ℝ) (hs : 0 < s) (ht : ∀ i ∈ S, s ≤ t i) :
    ∑ i ∈ S, (t i ^ p)⁻¹ ≤ 2*(K:ℝ)/(s^p) := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨j,hj,hmin⟩ := S.exists_min_image t hS
      let u := t j
      have hu : 0 < u := hs.trans_le (ht j hj)
      let A := S.filter fun i => t i ≤ 2*u
      let B := S.filter fun i => ¬t i ≤ 2*u
      have hA : A.card ≤ K := by
        apply ho u hu
        intro i hi
        obtain ⟨hi',hy⟩ := Finset.mem_filter.mp hi
        exact ⟨hmin i hi',hy⟩
      have hB : B ⊂ S := by
        refine Finset.filter_ssubset.mpr ⟨j,hj,?_⟩
        change ¬¬ u ≤ 2*u
        exact not_not.mpr (by linarith)
      have hsmall : (∑ i ∈ A, (t i ^ p)⁻¹) ≤ K/(u^p) := by
        apply (Finset.sum_le_card_nsmul A _ (u^p)⁻¹ (fun i hi => ?_)).trans
        · rw [nsmul_eq_mul,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (by positivity)
        · exact inv_anti₀ (pow_pos hu p)
            (pow_le_pow_left₀ hu.le (hmin i (Finset.mem_filter.mp hi).1) _)
      have hlarge : (∑ i ∈ B, (t i ^ p)⁻¹) ≤ K/(u^p) := by
        apply (ih B hB (2*u) (by positivity) ?_).trans
        · have h2 : (2:ℝ) ≤ 2^p := le_self_pow₀ (by norm_num) (by omega)
          rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
          apply le_trans _ (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (pow_pos hu _).le) (Nat.cast_nonneg K))
          exact le_of_eq (by ring)
        · intro i hi
          exact (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i => t i ≤ 2*u)]
      apply (add_le_add hsmall hlarge).trans
      rw [← add_div, ← two_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hs.le (ht j hj) _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      positivity

#print axioms Occupancy.inverse_sum
end HorizonTrace.Spacing

namespace HorizonTrace.Spacing
variable {X E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
variable {t : ℕ → ℝ} {C c : ℝ} {p : ℕ} {M : X → ℝ → E} {Y : X → ℕ → V}

structure SmoothSamples (t : ℕ → ℝ) (M : X → ℝ → E) (p : ℕ) (C : ℝ) : Prop where
  times : ∀ i, 0 < t i
  coeff : 0 < C
  regular : ∀ w i s, 0 < s → s ≤ t i →
    DifferentiableAt ℝ (M w) s ∧ ‖deriv (M w) s‖ ≤ C * s^p

theorem SmoothSamples.move (h : SmoothSamples t M p C) (w : X) {i j : ℕ}
    (hji : t j ≤ t i) :
    ‖M w (t i) - M w (t j)‖ ≤ C * t i^p * (t i - t j) := by
  have hx : ∀ s ∈ Set.Icc (t j) (t i),
      DifferentiableAt ℝ (M w) s ∧ ‖deriv (M w) s‖ ≤ C * t i^p := by
    intro s hs
    have hp : 0 < s := (h.times j).trans_le hs.1
    obtain ⟨hd,hb⟩ := h.regular w i s hp hs.2
    exact ⟨hd, hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le hs.2 _) h.coeff.le)⟩
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hx s hs).1) (fun s hs => (hx s hs).2) (convex_Icc (t j) (t i))
    (Set.left_mem_Icc.mpr hji) (Set.right_mem_Icc.mpr hji)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hji)] at he

/-- A single nonzero strongest coordinate followed by a zero matrix is
enough to force a gap. The constants can absorb the radius. -/
theorem inner_requires_spacing (h : SmoothSamples t M p C) (hm : Antitone t)
    (hc : 0 < c)
    (attain : ∀ i, ∃ w, c * t i^(p+1) ≤ ‖M w (t i)‖ ∧ M w (t (i+1)) = 0) :
    Separated t := by
  have hp := h.coeff
  refine ⟨C/(C+c),by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  intro i
  obtain ⟨w,hw,hz⟩ := attain i
  have hji := hm (Nat.le_succ i)
  have hb := h.move w hji
  rw [hz, sub_zero] at hb
  have hg : c * t i ≤ C * (t i - t (i+1)) := by
    apply le_of_mul_le_mul_left _ (pow_pos (h.times i) p)
    rw [pow_succ] at hw
    linarith only [hw,hb]
  have ht := mul_le_mul_of_nonneg_left hji hc.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [ht,hg]

/-- A reading attained at i remains large throughout a relative
neighborhood. Y can include all derivative rows. -/
theorem persistence (h : SmoothSamples t M p C) (hc : 0 < c)
    (control : ∀ w i, ‖M w (t i)‖ ≤ t i^(p+1) * ‖Y w i‖)
    {w : X} {i j : ℕ} (hi : c * t i^(p+1) ≤ ‖M w (t i)‖)
    (hji : t j ≤ t i) (hclose : t i - t j ≤ c/(2*C) * t i) :
    c/2 ≤ ‖Y w j‖ := by
  have hp := h.coeff
  have ht := h.times i
  have hmove := (h.move w hji).trans
    (mul_le_mul_of_nonneg_left hclose (by positivity))
  have he : C*t i^p*(c/(2*C)*t i) = c/2*t i^(p+1) := by
    rw [pow_succ]
    field_simp
  rw [he] at hmove
  have hl := (control w j).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (h.times j).le hji _) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos ht (p+1))
  linarith only [hi,hmove,hl,norm_le_norm_sub_add (M w (t i)) (M w (t j))]

theorem outer_requires_octaves (h : SmoothSamples t M p C) (hc : 0 < c)
    (control : ∀ w i, ‖M w (t i)‖ ≤ t i^(p+1) * ‖Y w i‖)
    (attain : ∀ i, ∃ w, c * t i^(p+1) ≤ ‖M w (t i)‖)
    {B : ℝ} (outer : ∀ w (S : Finset ℕ), ∑ i ∈ S, ‖Y w i‖^2 ≤ B^2) :
    BoundedOctaves t := by
  have hp := h.coeff
  obtain ⟨K,hK⟩ := exists_nat_ge (B^2 / (c/2)^2)
  apply of_neighborhood (show 0 < c/(2*C) by positivity) K
  intro i S hS
  obtain ⟨w,hw⟩ := attain i
  have hs : (∑ _j ∈ S, (c/2)^2) ≤ B^2 := by
    apply le_trans _ (outer w S)
    refine Finset.sum_le_sum fun j hj => ?_
    exact pow_le_pow_left₀ (by positivity)
      (persistence h hc control hw (hS j hj).1 (hS j hj).2) _
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hh := ((le_div_iff₀ (by positivity : 0 < (c/2)^2)).mpr hs).trans hK
  exact Nat.cast_le.mp hh

#print axioms SmoothSamples.move
#print axioms inner_requires_spacing
#print axioms persistence
#print axioms outer_requires_octaves
end HorizonTrace.Spacing

namespace HorizonTrace.Spacing
variable {t : ℕ → ℝ} {K : ℕ} {ρ : ℝ}

/-- Endpoints are included in each octave. A shift by K indices
must therefore reduce the time by strictly more than half. -/
theorem occupancy_iff (ht : ∀ i, 0 < t i) (hm : Antitone t) :
    Occupancy t K ↔ ∀ i, t (i+K) < t i / 2 := by
  constructor
  · intro ho i
    by_contra! h
    have hg : (Finset.Ico i (i+K+1)).card ≤ K := by
      apply ho (t i/2) (half_pos (ht i))
      intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
      exact ⟨h.trans (hm (show j ≤ i+K by omega)), (hm hl).trans_eq (by ring)⟩
    rw [Nat.card_Ico] at hg
    omega
  · intro h s hs S hS
    by_cases hne : S.Nonempty
    · let i := S.min' hne
      have hi : i ∈ S := Finset.min'_mem S hne
      have sub : S ⊆ Finset.Ico i (i+K) := by
        intro j hj
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj, ?_⟩
        by_contra! hle
        have hlt := (hm hle).trans_lt (h i)
        linarith only [hlt, (hS i hi).2, (hS j hj).1]
      exact (Finset.card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _

theorem choose_ratio (K : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1/2 < ρ^K := by
  have hp : 0 < (K:ℝ)+1 := by positivity
  let d : ℝ := 1 / (4*((K:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hd' : d < 1 := by
    unfold d
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨1 + (-d), by linarith, by linarith, ?_⟩
  have he : ((K:ℝ)+1)*d = 1/4 := by unfold d; field_simp
  exact lt_of_lt_of_le (by nlinarith) (one_add_mul_le_pow (a := -d) (by linarith) K)

theorem chain (i l : ℕ) (hr : 0 < ρ)
    (run : ∀ k < l, ρ * t (i+k) < t (i+k+1)) :
    ρ^l * t i ≤ t (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (ih (fun k hk => run k (by omega))) hr.le
    exact hh.trans (run l (by omega)).le

theorem first_gap (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (ho : Occupancy t K) (hr : 0 < ρ) (hg : 1/2 < ρ^K) (i : ℕ) :
    ∃ k < K, t (i+k+1) ≤ ρ * t (i+k) ∧ ∀ j < k, ρ * t (i+j) < t (i+j+1) := by
  have exists_gap : ∃ k : ℕ, k < K ∧ t (i+k+1) ≤ ρ * t (i+k) := by
    by_contra! hrun
    have h₁ := chain i K hr hrun
    have h₂ := mul_lt_mul_of_pos_right hg (ht i)
    linarith only [h₁, h₂, (occupancy_iff ht hm).mp ho i]
  obtain ⟨hl,hs⟩ := Nat.find_spec exists_gap
  refine ⟨_,hl,hs,fun j hj => ?_⟩
  exact lt_of_not_ge fun he => Nat.find_min exists_gap hj ⟨hj.trans hl, he⟩

/-- The starts b delimit the consecutive nonempty finite blocks. -/
structure Blocks (t : ℕ → ℝ) (K : ℕ) (ρ : ℝ) (b : ℕ → ℕ) : Prop where
  start : b 0 = 0
  inc : StrictMono b
  length : ∀ n, b (n+1) ≤ b n + K
  split : ∀ n, t (b (n+1)) ≤ ρ * t (b (n+1) - 1)
  run : ∀ n j, b n ≤ j → j+1 < b (n+1) → ρ * t j < t (j+1)

theorem block_partition (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (ho : Occupancy t K) (hr : 0 < ρ) (hg : 1/2 < ρ^K) :
    ∃ b, Blocks t K ρ b := by
  choose gap hgap using first_gap ht hm ho hr hg
  let b (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ i => i + gap i + 1) n
  have step (n : ℕ) : b (n+1) = b n + gap (b n) + 1 := rfl
  refine ⟨b,rfl,strictMono_nat_of_lt_succ (fun n => ?_),fun n => ?_,fun n => ?_,
    fun n j h₁ h₂ => ?_⟩
  · rw [step]; omega
  · rw [step]; have := (hgap (b n)).1; omega
  · rw [step, Nat.add_sub_cancel]
    exact (hgap (b n)).2.1
  · rw [step] at h₂
    have he := (hgap (b n)).2.2 (j - b n) (by omega)
    rwa [Nat.add_sub_of_le h₁] at he

#print axioms occupancy_iff
#print axioms choose_ratio
#print axioms chain
#print axioms first_gap
#print axioms block_partition
end HorizonTrace.Spacing

namespace HorizonTrace.Spacing
variable {t : ℕ → ℝ} {K : ℕ} {ρ : ℝ} {b : ℕ → ℕ}

theorem Blocks.cover (h : Blocks t K ρ b) (j : ℕ) :
    ∃! n, b n ≤ j ∧ j < b (n+1) := by
  have exists_block : ∀ i, ∃ n, b n ≤ i ∧ i < b (n+1) := by
    intro i
    induction i with
    | zero =>
      exact ⟨0, h.start.le, h.start.symm.trans_lt (h.inc (Nat.lt_succ_self _))⟩
    | succ i ih =>
      obtain ⟨n,hlo,hhi⟩ := ih
      by_cases hi : i+1 < b (n+1)
      · exact ⟨n,by omega,hi⟩
      · exact ⟨n+1, by omega, (show i+1 = b (n+1) by omega).trans_lt
          (h.inc (Nat.lt_succ_self _))⟩
  obtain ⟨n,hn⟩ := exists_block j
  refine ⟨n,hn,?_⟩
  rintro k ⟨hk,hk'⟩
  rcases lt_trichotomy k n with hkn|hkn|hkn
  · exact False.elim (hk'.not_ge ((h.inc.monotone hkn).trans hn.1))
  · exact hkn
  · exact False.elim (hn.2.not_ge ((h.inc.monotone hkn).trans hk))

theorem Blocks.within (h : Blocks t K ρ b) (ht : ∀ i, 0 < t i)
    (hm : Antitone t) (hr : 0 < ρ) (hr' : ρ < 1) (hg : 1/2 < ρ^K)
    {n j : ℕ} (hlo : b n ≤ j) (hhi : j < b (n+1)) :
    t (b n) / 2 < t j ∧ t j ≤ t (b n) := by
  refine ⟨?_, hm hlo⟩
  have hh := chain (t := t) (b n) (j - b n) hr (fun k hk =>
    h.run n (b n+k) (by omega) (by omega))
  rw [Nat.add_sub_of_le hlo] at hh
  have hk := h.length n
  have hp := hg.trans_le (pow_le_pow_of_le_one hr.le hr'.le (show j-b n ≤ K by omega))
  exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right hp (ht (b n))]) hh

theorem Blocks.scales (h : Blocks t K ρ b) (hm : Antitone t)
    (hr : 0 < ρ) (hr' : ρ < 1) : Separated (fun n => t (b n)) := by
  refine ⟨ρ,hr,hr',fun n => ?_⟩
  have he : b n < b (n+1) := h.inc (Nat.lt_succ_self n)
  exact (h.split n).trans (mul_le_mul_of_nonneg_left (hm (by omega)) hr.le)

/-- Changing the polarity of the time variable preserves the occupancy bound. -/
theorem Occupancy.reciprocal (ho : Occupancy t K) (ht : ∀ i, 0 < t i) :
    Occupancy (fun i => 1 / t i) K := by
  intro s hs S hS
  apply ho (1 / (2*s)) (by positivity)
  intro i hi
  obtain ⟨hl,hu⟩ := hS i hi
  refine ⟨(one_div_le (ht i) (by positivity)).mp hu, ?_⟩
  have he : t i ≤ 1/s := (le_one_div hs (ht i)).mp hl
  exact he.trans_eq (by field_simp)

/-- Uniform bound on any finite sum of powers below a given scale. -/
theorem Occupancy.power_sum (ho : Occupancy t K) (ht : ∀ i, 0 < t i)
    {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (s : ℝ) (hs : 0 < s)
    (h : ∀ i ∈ S, t i ≤ s) : ∑ i ∈ S, t i^p ≤ 2*(K:ℝ)*s^p := by
  have hh := (ho.reciprocal ht).inverse_sum hp S (1/s) (by positivity)
    (fun i hi => one_div_le_one_div_of_le (ht i) (h i hi))
  simpa [one_div,div_eq_mul_inv] using hh

theorem Occupancy.summable (ho : Occupancy t K) (ht : ∀ i, 0 < t i)
    (hm : Antitone t) {p : ℕ} (hp : 0 < p) : Summable fun i => t i^p := by
  apply summable_of_sum_le (c := 2*(K:ℝ)*t 0^p)
  · exact fun i => (pow_pos (ht i) p).le
  · exact fun S => ho.power_sum ht hp S (t 0) (ht 0) (fun i _ => hm (Nat.zero_le i))

#print axioms Blocks.cover
#print axioms Blocks.within
#print axioms Blocks.scales
#print axioms Occupancy.reciprocal
#print axioms Occupancy.power_sum
#print axioms Occupancy.summable
end HorizonTrace.Spacing

namespace HorizonTrace.Spacing
variable {X E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
variable {t : ℕ → ℝ} {C c : ℝ} {p : ℕ} {M : X → ℝ → E} {Y : X → ℕ → V}

/-- A one-point record is rapid, regardless of the spacing of the samples. -/
theorem single_rapid (ht : ∀ j, 0 < t j) (i : ℕ) (v : V) :
    ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖(Pi.single i v : ℕ → V) j‖ ≤ B * t j^d := by
  intro d
  have hd := pow_pos (ht i) d
  refine ⟨‖v‖/(t i)^d,div_nonneg (norm_nonneg _) hd.le,fun j => ?_⟩
  by_cases he : j = i
  · simp [he, div_mul_cancel₀ _ hd.ne']
  · simp only [Pi.single_apply,he,↓reduceIte,norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hd.le) (pow_pos (ht j) d).le

theorem single_budget (i : ℕ) (v : V) {r : ℝ} (hv : ‖v‖ ≤ r) (S : Finset ℕ) :
    ∑ j ∈ S, ‖(Pi.single i v : ℕ → V) j‖^2 ≤ r^2 := by
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by simp [hji])]
    simp only [Pi.single_eq_same]
    exact pow_le_pow_left₀ (norm_nonneg v) hv _
  · rw [Finset.sum_eq_zero (fun j hj =>
      by simp [show j ≠ i from fun e => hi (e ▸ hj)])]
    exact sq_nonneg _

/-- The derivative test applied to the rapid inner ball. It only uses
one unit direction of the output, namely the strongest measured slot. -/
theorem inner_ball (h : SmoothSamples t M p C) (hm : Antitone t)
    (hc : 0 < c) {r : ℝ} (v : V) (hv : ‖v‖ ≤ r)
    (test : ∀ w i, Y w i = v → c * t i^(p+1) ≤ ‖M w (t i)‖)
    (zero : ∀ w i, Y w i = 0 → M w (t i) = 0)
    (inner : ∀ y : ℕ → V, (∀ S : Finset ℕ, ∑ j ∈ S, ‖y j‖^2 ≤ r^2) →
      (∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖y j‖ ≤ B * t j^d) → ∃ w, Y w = y) :
    Separated t := by
  apply inner_requires_spacing h hm hc
  intro i
  obtain ⟨w,hw⟩ := inner (Pi.single i v) (single_budget i v hv) (single_rapid h.times i v)
  exact ⟨w, test w i (by simp [hw]), zero w (i+1) (by simp [hw])⟩

#print axioms single_rapid
#print axioms single_budget
#print axioms inner_ball
end HorizonTrace.Spacing
