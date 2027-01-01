import GeneralCover
import Functional

/-!
# From a normalized atom to uniform prefix complexity

Every oracle record has a length in bits, an output prefix length and
a dyadic threshold index. The stage increments are shared by all records
with the same output prefix length. The coding premise concerns the
individual interval occurrences, independently of any atom or measure.
-/

open MeasureTheory Filter Set Topology PiNat MovingIntervals TableForecast
open scoped ENNReal

noncomputable section
namespace UpperCode

abbrev Label (n : ℕ) := Fin n → Bool
abbrev Shares := (n : ℕ) → Label n → ℕ → ℚ

def prefixBits (x : Tape) (n : ℕ) : Label n := fun i => x i.val

variable {ι : Type*}

/-- Record j uses exactly the increments at its stated prefix length. -/
def records (g : Shares) (N : ι → ℕ) (j : ι) : Label (N j) → ℕ → ℚ :=
  g (N j)

/-- The given normalized measure is the limit of the tail ratios for
all words, with no requirement on the speed of convergence. -/
def RatioLaw (μ : Measure Tape) (α : ℝ) (r : ℕ → ℚ) (g : Shares) : Prop :=
  ∀ (x : Tape) (n : ℕ), Tendsto
    (fun s => (∑' i, (g n (prefixBits x n) (i+s) : ℝ)) / (α - (r s : ℝ)))
    atTop (𝓝 (μ.real (cylinder x n)))

/-- At each positive fixed threshold index a program for n can be used
to obtain a true record for (n,l). The overhead may depend on l. -/
def TrueRecords (K : ℕ → ℕ) (α : ℝ) (a b : ι → ℚ) (N length level : ι → ℕ) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ d : ℕ, ∀ n : ℕ, ∃ j : ι, N j = n ∧ level j = l ∧
    α ∈ Ioo (a j : ℝ) (b j) ∧ length j ≤ K n + d

/-- The Kraft coding input for discrete requests, including repetitions.
Whenever the total weight fits, the word labels can all be described at
the requested lengths plus one machine overhead. -/
def Codes (k : Word → ℕ) (α : ℝ) (r : ℕ → ℚ) (g : Shares)
    (a b : ι → ℚ) (N length level : ι → ℕ) : Prop :=
  ∀ c : ℕ,
    (∑' o : Occurrence (fun j => Label (N j)),
      (occurrenceWindow r (records g N) a b (fun j => threshold (level j)) o).indicator
        (fun _ => ((2 : ℝ≥0∞)^(length o.1 + level o.1 + c))⁻¹) α) ≤ 1 →
    ∃ d : ℕ, ∀ o : Occurrence (fun j => Label (N j)),
      α ∈ occurrenceWindow r (records g N) a b (fun j => threshold (level j)) o →
      k (List.ofFn o.2.2) ≤ length o.1 + level o.1 + c + d

variable {r : ℕ → ℚ} {g : Shares} {α : ℝ} {μ : Measure Tape}
    {a b : ι → ℚ} {N length level : ι → ℕ} {k : Word → ℕ} {K : ℕ → ℕ}

theorem share_summable (h0 : r 0 = 0) (hr : Monotone r)
    (hl : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 α))
    (hw : ∀ n t i, 0 ≤ g n t i)
    (hs : ∀ n i, ∑ t, g n t i = r (i+1) - r i)
    (n : ℕ) (t : Label n) : Summable (fun i => (g n t i : ℝ)) := by
  have hm : Monotone fun i => (r i : ℝ) := fun _ _ hij => Rat.cast_le.mpr (hr hij)
  have hz : (r 0 : ℝ) = 0 := by rw [h0, Rat.cast_zero]
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (increment_sum hz hm hl).summable
  · exact_mod_cast hw n t i
  · have hle : g n t i ≤ r (i+1) - r i := by
      rw [← hs n i]
      exact Finset.single_le_sum (f := fun u => g n u i)
        (fun u _ => hw n u i) (Finset.mem_univ t)
    simpa only [increment, Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hle

/-- The same overhead works for every heavy word in every true record.
The avoidance premise refers to the one test with the stated bounds. -/
theorem heavy_records [Countable ι]
    (h0 : r 0 = 0) (hr : Monotone r) (hbelow : ∀ i, (r i : ℝ) < α)
    (hl : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 α)) (hirr : ∀ v : ℚ, (v : ℝ) ≠ α)
    (hw : ∀ n t i, 0 ≤ g n t i)
    (hs : ∀ n i, ∑ t, g n t i = r (i+1) - r i)
    (hlaw : RatioLaw μ α r g)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator
      (fun _ => ((2 : ℝ≥0∞)^length j)⁻¹) z) ≤ 1)
    (havoid : (∀ m, IsOpen (overload r (records g N) a b length level m) ∧
      volume (overload r (records g N) a b length level m) ≤ ((2 : ℝ≥0∞)^m)⁻¹) →
        α ∉ ⋂ m, overload r (records g N) a b length level m)
    (hcode : Codes k α r g a b N length level) :
    ∃ c : ℕ, ∀ j, α ∈ Ioo (a j : ℝ) (b j) → ∀ y : Tape,
      (threshold (level j) : ℝ) < μ.real (cylinder y (N j)) →
      k (stem y (N j)) ≤ length j + level j + c := by
  have htest := dyadic_test (w := records g N) length level hr ha hb hab
    (fun j => hw (N j)) (fun j => hs (N j)) hk
  obtain ⟨⟨c,hc⟩, hcross⟩ := requests_of_avoidance length level hirr hbelow hl (havoid htest)
  rw [coverLoad_occurrences] at hc
  obtain ⟨d,hd⟩ := hcode c hc
  refine ⟨c+d, fun j hj y hmass => ?_⟩
  let t := prefixBits y (N j)
  obtain ⟨s,hs'⟩ := hcross j hj t _ (share_summable h0 hr hl hw hs _ t)
    (hlaw y (N j)) hmass
  have hdesc := hd ⟨j,s,t⟩ hs'
  rw [← Nat.add_assoc]
  exact hdesc

/-- A single positive index gives a strict threshold below the mass of
all cylinders of an atom, including the empty prefix. -/
theorem atom_threshold [IsProbabilityMeasure μ] {x : Tape} (hx : 0 < μ.real {x}) :
    ∃ l : ℕ, 0 < l ∧ ∀ n, (threshold l : ℝ) < μ.real (cylinder x n) := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hx (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨m+1, Nat.succ_pos m, fun n => ?_⟩
  have hsub : ({x} : Set Tape) ⊆ cylinder x n :=
    singleton_subset_iff.mpr (self_mem_cylinder x n)
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  rw [threshold, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, ← inv_pow, pow_succ]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (by norm_num)) hm

/-- Positive singleton mass gives a fixed additive complexity bound at
all lengths. The true program overhead is chosen only after the
threshold has been obtained from the atom. -/
theorem atom_upper [Countable ι] [IsProbabilityMeasure μ]
    (h0 : r 0 = 0) (hr : Monotone r) (hbelow : ∀ i, (r i : ℝ) < α)
    (hl : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 α)) (hirr : ∀ v : ℚ, (v : ℝ) ≠ α)
    (hw : ∀ n t i, 0 ≤ g n t i)
    (hs : ∀ n i, ∑ t, g n t i = r (i+1) - r i)
    (hlaw : RatioLaw μ α r g)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator
      (fun _ => ((2 : ℝ≥0∞)^length j)⁻¹) z) ≤ 1)
    (havoid : (∀ m, IsOpen (overload r (records g N) a b length level m) ∧
      volume (overload r (records g N) a b length level m) ≤ ((2 : ℝ≥0∞)^m)⁻¹) →
        α ∉ ⋂ m, overload r (records g N) a b length level m)
    (hcode : Codes k α r g a b N length level)
    (hrecords : TrueRecords K α a b N length level)
    (x : Tape) (hx : 0 < μ.real {x}) :
    ∃ e : ℕ, ∀ n, k (stem x n) ≤ K n + e := by
  obtain ⟨c,hc⟩ := heavy_records h0 hr hbelow hl hirr hw hs hlaw ha hb hab hk havoid hcode
  obtain ⟨l,hlpos,hmass⟩ := atom_threshold hx
  obtain ⟨d,hd⟩ := hrecords l hlpos
  refine ⟨d+l+c, fun n => ?_⟩
  obtain ⟨j,hN,hlevel,hj,hprog⟩ := hd n
  have h := hc j hj x
  rw [hN,hlevel] at h
  exact (h (hmass n)).trans (by omega)

end UpperCode
end

#print axioms UpperCode.share_summable
#print axioms UpperCode.heavy_records
#print axioms UpperCode.atom_threshold
#print axioms UpperCode.atom_upper
