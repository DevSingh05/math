import Budget
import Mathlib.Topology.Baire.Lemmas

/-! A single control with divergent energy.
The proof uses no separation, no occupancy bound, and no monotonicity of
the noise. The launch is fixed. The neighborhood hypothesis is supplied
by localized controls with quantitative response on a short tail. -/
open Filter Topology Set HorizonTrace.Budget
noncomputable section
namespace HorizonTrace.Singular

variable {t σ v : ℕ → ℝ} {T M : ℝ}

/-- Repeatedly remove the top octave of a finite set of weighted samples. -/
theorem finite_moment (ht : ∀ n, 0 < t n) (hv : ∀ n, 0 ≤ v n) (hm : Mass t v M)
    {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (hT : 0 ≤ T) (hb : ∀ i ∈ S, t i ≤ T) :
    ∑ i ∈ S, v i * t i ^ p ≤ 2*M*T^p := by
  have hM := hm.nonneg
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨j,hj,hmax⟩ := S.exists_max_image t hS
      let A := S.filter (fun i => t j / 2 ≤ t i)
      let B := S.filter (fun i => ¬ t j / 2 ≤ t i)
      have hA : (∑ i ∈ A, v i) ≤ M := by
        apply hm _ (half_pos (ht j))
        intro i hi
        obtain ⟨hi,hle⟩ := Finset.mem_filter.mp hi
        exact ⟨hle, (hmax i hi).trans_eq (by ring)⟩
      have hB : B ⊂ S := Finset.filter_ssubset.mpr
        ⟨j,hj,not_not.mpr (by linarith [ht j])⟩
      have ha : ∑ i ∈ A, v i * t i ^ p ≤ M*T^p := by
        calc
          _ ≤ ∑ i ∈ A, v i * T^p := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (ht i).le (hb i (Finset.mem_filter.mp hi).1) _) (hv i)
          _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right hA (pow_nonneg hT _)
      have hsmall : ∀ i ∈ B, t i ≤ T/2 := fun i hi =>
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le.trans
          (div_le_div_of_nonneg_right (hb j hj) (by norm_num))
      have hhalf : 2*M*(T/2)^p ≤ M*T^p := by
        rw [div_pow,← mul_div_assoc, div_le_iff₀ (by positivity)]
        have h2 : (2:ℝ) ≤ 2^p := le_self_pow₀ (by norm_num) hp.ne'
        exact le_trans (le_of_eq (by ring : 2*M*T^p = M*T^p*2))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hbb := (ih B hB (show 0 ≤ T/2 by positivity) hsmall).trans hhalf
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i => t j / 2 ≤ t i)]
      exact (add_le_add ha hbb).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      positivity

theorem moment (ht : ∀ n, 0 < t n) (hb : ∀ n, t n ≤ T)
    (hv : ∀ n, 0 ≤ v n) (hm : Mass t v M) {p : ℕ} (hp : 0 < p) :
    Summable (fun n => v n * t n^p) ∧
      (∑' n, v n * t n^p) ≤ 2*M*T^p := by
  have hn : 0 ≤ fun n => v n * t n^p :=
    fun n => mul_nonneg (hv n) (pow_pos (ht n) p).le
  have h := fun S => finite_moment ht hv hm hp S ((ht 0).le.trans (hb 0))
    (fun i _ => hb i)
  exact ⟨summable_of_sum_le hn h,Real.tsum_le_of_sum_le hn h⟩

def AllMoments (t σ : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ¬ Summable (fun n => t n^(2*d) / σ n^2)

def TailMass (t σ : ℕ → ℝ) : Prop :=
  ∃ (N e : ℕ) (M : ℝ), Mass (fun i => t (i+N))
    (fun i => t (i+N)^e / σ (i+N)^2) M

/-- The mass exponent e may be odd, as happens for half-integral scales. -/
theorem tail_obstruction (ht : ∀ n, 0 < t n) (hb : ∀ n, t n ≤ T)
    (ha : AllMoments t σ) : ¬TailMass t σ := by
  rintro ⟨N,e,M,hm⟩
  have hv (i : ℕ) : 0 ≤ t (i+N)^e / σ (i+N)^2 :=
    div_nonneg (pow_pos (ht _) _).le (sq_nonneg _)
  have hs := (moment (fun i => ht (i+N)) (fun i => hb (i+N)) hv hm
    (p := e+2) (by omega)).1
  apply ha (e+1)
  apply (summable_nat_add_iff N).mp
  exact hs.congr (fun i => by
    rw [show 2*(e+1) = e+(e+2) by omega, pow_add]
    ring)

def Flat (t f : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * t n^d

def term (σ f : ℕ → ℝ) (n : ℕ) : ℝ := (f n / σ n)^2

theorem Flat.sub {f g : ℕ → ℝ} (hf : Flat t f) (hg : Flat t g) :
    Flat t (fun n => f n - g n) := by
  intro d
  obtain ⟨C,hc,hd⟩ := hf d
  obtain ⟨B,hb,he⟩ := hg d
  exact ⟨C+B,add_nonneg hc hb,fun n => (abs_sub _ _).trans
    ((add_le_add (hd n) (he n)).trans_eq (add_mul C B (t n^d)).symm)⟩

theorem finite_energy {f : ℕ → ℝ} (hf : Flat t f) (h : ¬AllMoments t σ) :
    Summable (term σ f) := by
  unfold AllMoments at h
  push Not at h
  obtain ⟨d,hd⟩ := h
  obtain ⟨C,_,hc⟩ := hf d
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hd.mul_left (C^2))
  intro n
  have hm := pow_le_pow_left₀ (abs_nonneg _) (hc n) 2
  rw [sq_abs,mul_pow] at hm
  rw [div_pow,← mul_div_assoc,Nat.mul_comm 2 d,pow_mul]
  exact div_le_div_of_nonneg_right hm (sq_nonneg _)

theorem all_pairs {X : Type*} {F : X → ℕ → ℝ}
    (hf : ∀ x, Flat t (F x)) (h : ¬AllMoments t σ) (x y : X) :
    Summable (term σ (fun n => F x n - F y n)) :=
  finite_energy ((hf x).sub (hf y)) h

variable {X : Type*} [TopologicalSpace X] {F : X → ℕ → ℝ}

def LocalMass (t σ : ℕ → ℝ) (F : X → ℕ → ℝ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ E : ℝ,
    (∀ x ∈ U, ∀ N, ∑ i ∈ Finset.range N, term σ (F x) i ≤ E) → TailMass t σ

def exceed (σ : ℕ → ℝ) (F : X → ℕ → ℝ) (L : ℕ) : Set X :=
  ⋃ N : ℕ, {x | (L : ℝ) < ∑ i ∈ Finset.range N, term σ (F x) i}

theorem opened (hf : ∀ i, Continuous (fun x => F x i)) (L : ℕ) :
    IsOpen (exceed σ F L) := by
  apply isOpen_iUnion
  intro N
  apply isOpen_lt continuous_const
  apply continuous_finsetSum
  intro i _
  exact ((hf i).div_const (σ i)).pow 2

theorem dense_exceed (ht : ∀ n, 0 < t n) (hb : ∀ n, t n ≤ T)
    (ha : AllMoments t σ) (hm : LocalMass t σ F) (L : ℕ) : Dense (exceed σ F L) := by
  apply dense_iff_inter_open.mpr
  intro U hu hU
  by_contra hn
  apply tail_obstruction ht hb ha
  apply hm U hu hU L
  intro x hx N
  apply le_of_not_gt
  intro h
  exact hn ⟨x,hx,mem_iUnion.mpr ⟨N,h⟩⟩

omit [TopologicalSpace X] in
theorem divergence :
    {x : X | ¬ Summable (term σ (F x))} = ⋂ L : ℕ, exceed σ F L := by
  ext x
  simp only [mem_ofPred_eq,mem_iInter,exceed,mem_iUnion]
  constructor
  · intro h L
    by_contra hn
    apply h
    exact summable_of_sum_range_le (fun _ => sq_nonneg _) (c := (L:ℝ))
      (fun N => le_of_not_gt fun hg => hn ⟨N,hg⟩)
  · intro h hs
    obtain ⟨L,hL⟩ := exists_nat_gt (∑' i, term σ (F x) i)
    obtain ⟨N,hN⟩ := h L
    exact hL.not_ge (hN.le.trans (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)))

theorem residual_divergence [BaireSpace X] (ht : ∀ n, 0 < t n) (hb : ∀ n, t n ≤ T)
    (hf : ∀ i, Continuous (fun x => F x i))
    (ha : AllMoments t σ) (hm : LocalMass t σ F) :
    let D := {x : X | ¬ Summable (term σ (F x))}
    IsGδ D ∧ Dense D ∧ D ∈ residual X := by
  dsimp only
  rw [divergence]
  have hg := IsGδ.iInter (fun L => (opened (σ := σ) hf L).isGδ)
  have hd := dense_iInter_of_isOpen (opened hf) (dense_exceed ht hb ha hm)
  exact ⟨hg,hd,mem_residual.mpr ⟨_,Set.Subset.rfl,hg,hd⟩⟩

theorem threshold [BaireSpace X] [Nonempty X] (ht : ∀ n, 0 < t n)
    (hb : ∀ n, t n ≤ T) (hf : ∀ i, Continuous (fun x => F x i))
    (hm : LocalMass t σ F) (hflat : ∀ x, Flat t (F x)) :
    (∃ x : X, ¬ Summable (term σ (F x))) ↔ AllMoments t σ := by
  constructor
  · rintro ⟨x,hx⟩
    exact of_not_not (fun h => hx (finite_energy (hflat x) h))
  · intro ha
    exact (residual_divergence ht hb hf ha hm).2.1.nonempty

/-- A local, time-shifted version of the measurement hypothesis.
b is the amplitude corresponding to the local data order.
Two times its power is an integer e. -/
def LocalHits (t : ℕ → ℝ) (F : X → ℕ → ℝ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (N e L : ℕ) (η c : ℝ) (b : ℕ → ℝ),
      0 < η ∧ 0 < c ∧ (∀ i, 0 < b i) ∧ (∀ i, b i^2 = t (i+N)^e) ∧
      Hits (fun i => t (i+N)) (fun (x : U) i => F x.val (i+N) / b i) η c L

theorem neighborhoods (hh : LocalHits t F) (hσ : ∀ i, 0 < σ i) : LocalMass t σ F := by
  intro U hu hU E he
  obtain ⟨N,e,L,η,c,b,hη,hc,hb,hp,hw⟩ := hh U hu hU
  let v (i : ℕ) := b i ^ 2 / σ (i+N)^2
  have hv (i : ℕ) : 0 ≤ v i := by unfold v; positivity
  have he' : Energy v (fun (x : U) i => F x.val (i+N) / b i) E := by
    intro x S
    have eq (i : ℕ) : v i * ‖F x.val (i+N) / b i‖^2 =
        term σ (F x.val) (i+N) := by
      have hb' := hb i
      have hσ' := hσ (i+N)
      simp only [Real.norm_eq_abs,sq_abs,v,term]
      field_simp
    simp_rw [eq]
    let k := S.sup id + 1
    have hs : S ⊆ Finset.range k := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sq_nonneg _)).trans
    have ha := he x.val x.property (N+k)
    rw [Finset.sum_range_add] at ha
    have hpref : 0 ≤ ∑ i ∈ Finset.range N, term σ (F x.val) i :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    apply le_trans _ ((le_add_of_nonneg_left hpref).trans ha)
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp only [term, Nat.add_comm N i])
  have hm := necessary hv hc hη hw he'
  unfold v at hm
  simp_rw [hp] at hm
  exact ⟨N,e,_,hm⟩

theorem localized_threshold [BaireSpace X] [Nonempty X] (ht : ∀ n, 0 < t n)
    (hb : ∀ n, t n ≤ T) (hσ : ∀ i, 0 < σ i) (hf : ∀ i, Continuous (fun x => F x i))
    (hh : LocalHits t F) (hflat : ∀ x, Flat t (F x)) :
    (∃ x : X, ¬ Summable (term σ (F x))) ↔ AllMoments t σ :=
  threshold ht hb hf (neighborhoods hh hσ) hflat

#print axioms finite_moment
#print axioms moment
#print axioms tail_obstruction
#print axioms Flat.sub
#print axioms finite_energy
#print axioms all_pairs
#print axioms opened
#print axioms dense_exceed
#print axioms divergence
#print axioms residual_divergence
#print axioms threshold
#print axioms neighborhoods
#print axioms localized_threshold

end HorizonTrace.Singular
