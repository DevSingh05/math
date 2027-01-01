import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted energy on an arbitrary schedule.
Each finite weighted record is reduced to a subrecord with no two
times in a common closed octave. Conversely a finite family of local
witnesses bounds the weight of all samples in one short interval. -/
open Finset
noncomputable section
namespace HorizonTrace.Budget

variable {X V : Type*} [NormedAddCommGroup V]
variable {t v : ℕ → ℝ} {Y : X → ℕ → V} {M B E c η : ℝ} {L : ℕ}

def Mass (t v : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ S : Finset ℕ, (∀ i ∈ S, s ≤ t i ∧ t i ≤ 2*s) → ∑ i ∈ S, v i ≤ M

def Sparse (t : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*t i < t j ∨ 2*t j < t i

def Unweighted (t : ℕ → ℝ) (Y : X → ℕ → V) (B : ℝ) : Prop :=
  ∀ x S, Sparse t S → ∑ i ∈ S, ‖Y x i‖^2 ≤ B

def Energy (v : ℕ → ℝ) (Y : X → ℕ → V) (E : ℝ) : Prop :=
  ∀ x (S : Finset ℕ), ∑ i ∈ S, v i * ‖Y x i‖^2 ≤ E

def Hits (t : ℕ → ℝ) (Y : X → ℕ → V) (η c : ℝ) (L : ℕ) : Prop :=
  ∀ i, ∃ w : Fin L → X, ∀ j, t j ≤ t i → t i - t j ≤ η*t i →
    c ≤ ∑ l, ‖Y (w l) j‖^2

theorem Mass.nonneg (h : Mass t v M) : 0 ≤ M := by
  simpa using h 1 one_pos ∅ (by simp)

theorem neighbor_mass (ht : ∀ i, 0 < t i) (h : Mass t v M)
    (i : ℕ) (S : Finset ℕ) (hs : ∀ j ∈ S, t i / 2 ≤ t j ∧ t j ≤ 2*t i) :
    ∑ j ∈ S, v j ≤ 2*M := by
  have h1 := h (t i/2) (half_pos (ht i)) (S.filter (fun j => t j ≤ t i)) (by
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact ⟨(hs j hj).1,by linarith⟩)
  have h2 := h (t i) (ht i) (S.filter (fun j => ¬t j ≤ t i)) (by
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact ⟨le_of_not_ge hji,(hs j hj).2⟩)
  rw [← sum_filter_add_sum_filter_not S (fun j => t j ≤ t i), two_mul]
  exact add_le_add h1 h2

/-- Keep a largest remaining value and discard its two neighboring
octaves. Repeat on the strict complement. No time ordering is required. -/
theorem greedy (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i) (h : Mass t v M)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset ℕ) :
    ∃ A ⊆ S, Sparse t A ∧ (∑ i ∈ S, v i * f i) ≤ 2*M * ∑ i ∈ A, f i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image f hne
      let D := fun j => t i / 2 ≤ t j ∧ t j ≤ 2*t i
      let A := S.filter D
      let R := S.filter (fun j => ¬ D j)
      have hD : D i := by unfold D; constructor <;> linarith [ht i]
      have hsub : R ⊂ S := filter_ssubset.mpr ⟨i,hi,not_not.mpr hD⟩
      obtain ⟨T,hT,hsp,hb⟩ := ih R hsub
      have hout (j : ℕ) (hj : j ∈ T) := (mem_filter.mp (hT hj)).2
      have hp (j : ℕ) (hj : j ∈ T) : 2*t i < t j ∨ 2*t j < t i := by
        have hc := hout j hj
        unfold D at hc
        by_cases hz : 2*t i < t j
        · exact Or.inl hz
        have hz' : ¬ t i / 2 ≤ t j := fun hh => hc ⟨hh,le_of_not_gt hz⟩
        exact Or.inr (by linarith)
      have hA : ∑ j ∈ A, v j * f j ≤ 2*M * f i := by
        calc
          _ ≤ ∑ j ∈ A, v j * f i := sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hmax j (mem_filter.mp hj).1) (hv _)
          _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (neighbor_mass ht h i A (fun _ hj => (mem_filter.mp hj).2)) (hf _)
      refine ⟨insert i T, insert_subset hi (hT.trans hsub.1),?_,?_⟩
      · intro j hj k hk hne
        rcases mem_insert.mp hj with hji|hj' <;> rcases mem_insert.mp hk with hki|hk'
        · exact (hne (hji.trans hki.symm)).elim
        · rw [hji]; exact hp _ hk'
        · rw [hki]; exact (hp _ hj').symm
        · exact hsp _ hj' _ hk' hne
      · rw [sum_insert (show i ∉ T from fun h => hout i h hD), mul_add,
          ← sum_filter_add_sum_filter_not S D]
        exact add_le_add hA hb
    · refine ⟨∅,empty_subset _, by simp [Sparse],?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem upper (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i)
    (h : Mass t v M) (hu : Unweighted t Y B) : Energy v Y (2*M*B) := by
  intro x S
  obtain ⟨A,_,hsp,he⟩ := greedy ht hv h (fun n => ‖Y x n‖^2) (fun _ => sq_nonneg _) S
  exact he.trans (mul_le_mul_of_nonneg_left (hu x A hsp) (mul_nonneg (by norm_num) h.nonneg))

theorem local_mass (hv : ∀ i, 0 ≤ v i) (hc : 0 < c)
    (h : Hits t Y η c L) (he : Energy v Y E)
    (i : ℕ) (S : Finset ℕ) (hs : ∀ j ∈ S, t j ≤ t i ∧ t i-t j ≤ η*t i) :
    ∑ j ∈ S, v j ≤ L*E/c := by
  obtain ⟨w,hw⟩ := h i
  rw [le_div_iff₀ hc, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ S, v j * ∑ l, ‖Y (w l) j‖^2 := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hw j (hs j hj).1 (hs j hj).2) (hv j)
    _ ≤ _ := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      simpa using (sum_le_sum (s := univ) (g := fun _ : Fin L => E)
        (fun l _ => he (w l) S))

def bins (η : ℝ) := ⌊(2:ℝ)/η⌋₊+1

theorem necessary (hv : ∀ i, 0 ≤ v i) (hc : 0 < c) (hη : 0 < η)
    (h : Hits t Y η c L) (he : Energy v Y E) :
    Mass t v (bins η * (L*E/c)) := by
  intro s hs S hS
  let f := fun i => ⌊t i / (η*s)⌋₊
  have hd := mul_pos hη hs
  have hf : ∀ i ∈ S, f i ∈ range (bins η) := by
    intro i hi
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_div_iff₀ hd hη]
    nlinarith [mul_le_mul_of_nonneg_right (hS i hi).2 hη.le]
  rw [← sum_fiberwise_of_maps_to hf]
  have hloc := local_mass hv hc h he
  apply (sum_le_card_nsmul _ _ ((L:ℝ)*E/c) _).trans_eq
  · rw [card_range,nsmul_eq_mul]
  intro b _
  let T := S.filter (fun j => f j = b)
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,hmax⟩ := T.exists_max_image t hT
    apply hloc i
    intro j hj
    refine ⟨hmax j hj,?_⟩
    obtain ⟨hi',hfi⟩ := mem_filter.mp hi
    obtain ⟨hj',hfj⟩ := mem_filter.mp hj
    have htj : 0 ≤ t j := hs.le.trans (hS j hj').1
    have hu : t i / (η*s) < (f i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : (f j : ℝ) ≤ t j / (η*s) := Nat.floor_le (div_nonneg htj hd.le)
    rw [hfi,← hfj] at hu
    have hb : t i / (η*s) < t j / (η*s) + 1 := hu.trans_le (by linarith)
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hd, one_mul] at hb
    exact hb.le.trans (mul_le_mul_of_nonneg_left (hS i hi').1 hη.le)
  · change ∑ i ∈ T, v i ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact hloc 0 ∅ (by simp)

theorem criterion (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i)
    (hu : Unweighted t Y B) (hc : 0 < c) (hη : 0 < η)
    (h : Hits t Y η c L) :
    (∃ E, Energy v Y E) ↔ ∃ M, Mass t v M := by
  constructor
  · rintro ⟨E,he⟩
    exact ⟨_,necessary hv hc hη h he⟩
  · rintro ⟨M,hM⟩
    exact ⟨_,upper ht hv hM hu⟩

/-- A single persistent witness per reference time. -/
theorem single_hit (hc : 0 < c)
    (h : ∀ i, ∃ x, ∀ j, t j ≤ t i → t i - t j ≤ η*t i → c ≤ ‖Y x j‖) :
    Hits t Y η (c^2) 1 := by
  intro i
  obtain ⟨x,hx⟩ := h i
  refine ⟨fun _ => x,fun j hj hd => ?_⟩
  simpa using pow_le_pow_left₀ hc.le (hx j hj hd) 2

theorem series (hv : ∀ i, 0 ≤ v i) (h : Energy v Y E) (x : X) :
    Summable (fun i => v i * ‖Y x i‖^2) ∧ (∑' i, v i * ‖Y x i‖^2) ≤ E := by
  have hn : 0 ≤ fun i => v i * ‖Y x i‖^2 :=
    fun i => mul_nonneg (hv i) (sq_nonneg _)
  exact ⟨summable_of_sum_le hn (h x), Real.tsum_le_of_sum_le hn (h x)⟩

section Curve
variable [NormedSpace ℝ V] {C : ℝ}

/-- A derivative bound C/s on the normalized trajectory makes samples
close in relative time remain large, with explicit constants. -/
theorem movement (ht : ∀ i, 0 < t i) (hC : 0 < C)
    (F : ℝ → V) {i j : ℕ}
    (hd : ∀ s, 0 < s → s ≤ t i → DifferentiableAt ℝ F s ∧ ‖deriv F s‖ ≤ C/s)
    (hji : t j ≤ t i) (hh : t i - t j ≤ t i/2) :
    ‖F (t i) - F (t j)‖ ≤ (2*C/t i)*(t i-t j) := by
  have hi := ht i
  have hj := ht j
  have h : ∀ s ∈ Set.Icc (t j) (t i),
      DifferentiableAt ℝ F s ∧ ‖deriv F s‖ ≤ 2*C/t i := by
    intro s hs
    have hp := hj.trans_le hs.1
    obtain ⟨hf,hb⟩ := hd s hp hs.2
    refine ⟨hf,hb.trans ((div_le_div_iff₀ hp hi).mpr ?_)⟩
    have h1 : t i ≤ 2*s := by linarith [hs.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (h s hs).1)
    (fun s hs => (h s hs).2) (convex_Icc _ _) (Set.left_mem_Icc.mpr hji) (Set.right_mem_Icc.mpr hji)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hji)] at hm

theorem smooth_hits (ht : ∀ i, 0 < t i) (hc : 0 < c) (hC : 0 < C) (F : X → ℝ → V)
    (hd : ∀ x i s, 0 < s → s ≤ t i →
      DifferentiableAt ℝ (F x) s ∧ ‖deriv (F x) s‖ ≤ C/s)
    (he : ∀ x n, ‖Y x n‖ = ‖F x (t n)‖)
    (ha : ∀ i, ∃ x, c ≤ ‖Y x i‖) :
    Hits t Y (min (1/2) (c/(4*C))) ((c/2)^2) 1 := by
  apply single_hit (half_pos hc)
  intro i
  obtain ⟨x,hx⟩ := ha i
  refine ⟨x,fun j hji hclose => ?_⟩
  have hi := ht i
  have h1 : t i - t j ≤ t i/2 := by
    linarith only [hclose, mul_le_mul_of_nonneg_right
      (min_le_left (1/2:ℝ) (c/(4*C))) hi.le]
  have h2 := hclose.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hi.le)
  have hu := (movement ht hC (F x) (hd x i) hji h1).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [show 2*C/t i*(c/(4*C)*t i) = c/2 by field_simp; ring] at hu
  rw [he] at hx ⊢
  linarith only [hx,hu,norm_le_norm_sub_add (F x (t i)) (F x (t j))]
end Curve

/-- The viewing direction at each sample can be extended separately
as a smooth scalar test. At each anchor i one fixed menu of L controls
suffices if each test direction sees one of them. The winning control
may depend on the test direction. -/
theorem menu_hits {C : ℝ} (ht : ∀ i, 0 < t i) (hc : 0 < c) (hC : 0 < C)
    (F : X → ℕ → ℝ → ℝ)
    (hd : ∀ x j i s, 0 < s → s ≤ t i →
      DifferentiableAt ℝ (F x j) s ∧ ‖deriv (F x j) s‖ ≤ C/s)
    (ha : ∀ i, ∃ w : Fin L → X, ∀ j, ∃ l, c ≤ ‖F (w l) j (t i)‖) :
    Hits t (fun x j => F x j (t j)) (min (1/2) (c/(4*C))) ((c/2)^2) L := by
  intro i
  obtain ⟨w,hw⟩ := ha i
  refine ⟨w,fun j hji hclose => ?_⟩
  obtain ⟨l,hl⟩ := hw j
  have hi := ht i
  have h1 : t i - t j ≤ t i/2 := by
    linarith only [hclose, mul_le_mul_of_nonneg_right
      (min_le_left (1/2:ℝ) (c/(4*C))) hi.le]
  have h2 := hclose.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hi.le)
  have hu := (movement ht hC (F (w l) j) (hd (w l) j i) hji h1).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [show 2*C/t i*(c/(4*C)*t i) = c/2 by field_simp; ring] at hu
  have hb : c/2 ≤ ‖F (w l) j (t j)‖ := by
    linarith only [hl,hu,norm_le_norm_sub_add (F (w l) j (t i)) (F (w l) j (t j))]
  exact (pow_le_pow_left₀ (half_pos hc).le hb 2).trans
    (Finset.single_le_sum (f := fun k => ‖F (w k) j (t j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l))

/-- Two quadratures suffice for any real projection of a complex slot. -/
theorem quadratures {a b r : ℝ} (h : a^2+b^2 = 1) (hr : 0 ≤ r) :
    r/2 ≤ ‖a*r‖ ∨ r/2 ≤ ‖b*r‖ := by
  have hh : (1:ℝ)/2 ≤ |a| ∨ (1:ℝ)/2 ≤ |b| := by
    by_contra! he
    have ha := mul_self_lt_mul_self (abs_nonneg a) he.1
    have hb := mul_self_lt_mul_self (abs_nonneg b) he.2
    rw [← sq,sq_abs] at ha hb
    linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hr]
  rcases hh with ha|hb
  · exact Or.inl (by linarith [mul_le_mul_of_nonneg_right ha hr])
  · exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hb hr])

/-- In the scalar application b i is the predicted size at index i
and σ i is the error standard deviation. Positivity avoids zero scales. -/
theorem scalar_criterion {F : X → ℕ → ℝ} {b σ : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hb : ∀ i, 0 < b i) (hσ : ∀ i, 0 < σ i)
    (hu : Unweighted t (fun x i => F x i / b i) B)
    (hc : 0 < c) (hη : 0 < η)
    (hh : Hits t (fun x i => F x i / b i) η c L) :
    (∃ E, ∀ x (S : Finset ℕ), ∑ i ∈ S, (F x i/σ i)^2 ≤ E) ↔
    ∃ M, Mass t (fun i => (b i)^2 / (σ i)^2) M := by
  have hv : ∀ i, 0 ≤ (b i)^2 / (σ i)^2 := fun i => by positivity
  have he := criterion ht hv hu hc hη hh
  have eq (x : X) (i : ℕ) :
      b i^2 / σ i^2 * ‖F x i / b i‖^2 = (F x i / σ i)^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    have hi := hb i
    have hj := hσ i
    field_simp
  simpa only [Energy, eq] using he

#print axioms Mass.nonneg
#print axioms neighbor_mass
#print axioms greedy
#print axioms upper
#print axioms local_mass
#print axioms necessary
#print axioms criterion
#print axioms single_hit
#print axioms series
#print axioms movement
#print axioms smooth_hits
#print axioms menu_hits
#print axioms quadratures
#print axioms scalar_criterion
end HorizonTrace.Budget
