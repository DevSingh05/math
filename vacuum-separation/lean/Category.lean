import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Baire.Lemmas

section CategoryPart

/-! A point of X is an entire comparison including the known launch, both labels and both axes. -/
noncomputable section
open Filter Topology Set
namespace VacuumRate

def time (k : ℕ) := (1/2 : ℝ)^k
def Beats (g : ℕ → ℝ) : Prop := ∀ d N : ℕ, ∃ k ≥ N, g k < time k ^ d
def Flat (f : ℕ → ℝ) : Prop := ∀ d : ℕ, ∀ᶠ k in atTop, |f k| ≤ time k ^ d

theorem time_pos (k : ℕ) : 0 < time k := by unfold time; positivity
theorem time_le_one (k : ℕ) : time k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem time_zero : Tendsto time atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem Beats.often {g : ℕ → ℝ} (hg : Beats g) (d : ℕ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p k) :
    ∃ k, p k ∧ c * g k < time k ^ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hp.and (time_zero.eventually (gt_mem_nhds (one_div_pos.mpr hc))))
  obtain ⟨k,hk,h⟩ := hg (d+1) N
  have h' : c * time k < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).mp (hN k hk).2
  refine ⟨k,(hN k hk).1, (mul_lt_mul_of_pos_left h hc).trans ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_lt_of_lt_one_right (pow_pos (time_pos k) d) h'

theorem flat_obstruction {g f : ℕ → ℝ} (hg : ¬ Beats g) (hf : Flat f)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ k in atTop, |f k| < c * g k := by
  unfold Beats at hg
  push Not at hg
  obtain ⟨d,N,hN⟩ := hg
  filter_upwards [hf (d+1),eventually_ge_atTop N,time_zero.eventually (gt_mem_nhds hc)]
    with k hk hk' hlt
  rw [pow_succ, mul_comm] at hk
  exact hk.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt (hN k hk')
    (time_pos k).le ((pow_pos (time_pos k) d).trans_le (hN k hk')))

variable {Y X : Type*} [TopologicalSpace Y]

def Loud (f : Y → ℕ → X → Fin 64 → ℝ) (k : ℕ) (b : ℝ) : Set Y :=
  {y | ∀ x, ∃ i, b < |f y k x i|}

theorem loud_open [TopologicalSpace X] [CompactSpace X] {f : Y → ℕ → X → Fin 64 → ℝ}
    (k : ℕ) (b : ℝ) (hf : ∀ i, Continuous (fun z : Y × X => f z.1 k z.2 i)) :
    IsOpen (Loud f k b) := by
  let s : Set (Y × X) := ⋂ i, {z | |f z.1 k z.2 i| ≤ b}
  have hs : IsClosed s := isClosed_iInter fun i =>
    isClosed_le (hf i).abs continuous_const
  have he : Loud f k b = (Prod.fst '' s)ᶜ := by
    ext y
    simp [Loud,s,Set.mem_image, Prod.exists]
  rw [he]
  exact (isClosedMap_fst_of_compactSpace s hs).isOpen_compl

def LocalPower (f : Y → ℕ → X → Fin 64 → ℝ) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ d : ℕ, ∀ᶠ k in atTop, (U ∩ Loud f k (time k ^ d)).Nonempty

def Bursts (f : Y → ℕ → X → Fin 64 → ℝ) (g : ℕ → ℝ) (y : Y) : Prop :=
  ∀ n N : ℕ, ∃ k ≥ N, y ∈ Loud f k (((n : ℝ) + 1) * g k)

theorem generic_bursts {g : ℕ → ℝ} {f : Y → ℕ → X → Fin 64 → ℝ}
    (hg : Beats g) (ho : ∀ k b, IsOpen (Loud f k b)) (hp : LocalPower f) :
    ∀ᶠ y in residual Y, Bursts f g y := by
  unfold Bursts
  refine eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun N => ?_
  let S := ⋃ k ≥ N, Loud f k (((n : ℝ) + 1) * g k)
  have op : IsOpen S := isOpen_biUnion fun k _ => ho k _
  have hd : Dense S := by
    apply dense_iff_inter_open.mpr
    intro U hU hu
    obtain ⟨d,h⟩ := hp U hU hu
    obtain ⟨k,⟨hk,y,hy,hy'⟩,hle⟩ := hg.often d (show 0 < (n:ℝ)+1 by positivity)
      ((eventually_ge_atTop N).and h)
    refine ⟨y,hy,mem_iUnion₂.mpr ⟨k,hk,?_⟩⟩
    intro x
    obtain ⟨i,hi⟩ := hy' x
    exact ⟨i,hle.trans hi⟩
  exact (show ∀ᶠ y in residual Y, y ∈ S from residual_of_dense_open op hd).mono
    fun _ h => by obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp h; exact ⟨i,hi,hp⟩

omit [TopologicalSpace Y] in
theorem no_bursts {g : ℕ → ℝ} (hg : ¬ Beats g) {f : Y → ℕ → X → Fin 64 → ℝ}
    {y : Y} {x : X} (hf : ∀ i, Flat (fun k => f y k x i)) : ¬ Bursts f g y := by
  intro h
  have hev := eventually_all.mpr fun i => flat_obstruction hg (hf i)
    (show (0:ℝ) < 1 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  obtain ⟨k,hk,h'⟩ := h 0 N
  obtain ⟨i,hi⟩ := h' x
  exact lt_asymm hi (by simpa using hN k hk i)

theorem generic_quiet {q : Y → ℕ → ℝ} (ho : ∀ k b, IsOpen {y | q y k < b})
    (hd : Dense {y | ∀ᶠ k in atTop, q y k = 0})
    {g : ℕ → ℝ} (hg : ∀ k, 0 < g k) :
    ∀ᶠ y in residual Y, ∀ n N : ℕ, ∃ k ≥ N, q y k < g k / ((n:ℝ)+1) := by
  refine eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun N => ?_
  let S := ⋃ k ≥ N, {y | q y k < g k / ((n:ℝ)+1)}
  have op : IsOpen S := isOpen_biUnion fun k _ => ho k _
  have hs : Dense S := by
    apply hd.mono
    intro y hy
    obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop N).and
      (show ∀ᶠ k in atTop, q y k = 0 from hy)).exists
    refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
    change q y k < _
    rw [he]
    exact div_pos (hg _) (by positivity)
  exact (show ∀ᶠ y in residual Y, y ∈ S from residual_of_dense_open op hs).mono
    fun _ h => by obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp h; exact ⟨i,hi,hp⟩

theorem simultaneously [BaireSpace Y] {ι : Type*} [Countable ι]
    {P : ι → Y → Prop} (h : ∀ i, ∀ᶠ y in residual Y, P i y) :
    ∃ S : Set Y, S ⊆ {y | ∀ i, P i y} ∧ IsGδ S ∧ Dense S :=
  mem_residual.mp (eventually_countable_forall.mpr h)

#print axioms time_pos
#print axioms time_le_one
#print axioms time_zero
#print axioms Beats.often
#print axioms flat_obstruction
#print axioms loud_open
#print axioms generic_bursts
#print axioms no_bursts
#print axioms generic_quiet
#print axioms simultaneously
end VacuumRate

end
end CategoryPart
