import Functional

/-!
# A common lower fraction for finitely many predictions

At any requested precision take the list of all the bounded machine
predictions, padding late or unanswered bits by zero. For the event
that at least one machine computes the whole target, finite clopen
regions give simultaneous lower bounds at each fixed precision. No
independence between machines is required.
-/

open MeasureTheory Set Filter Topology PiNat TableForecast

namespace ForecastList
noncomputable section

variable {k : ℕ}

/-- The first s bits are simulated with time bound s. -/
def trial (M : Machine) (a Y : ℕ → Tape) (s : ℕ) : Tape :=
  fun i => if i < s then (M.run s i (a s) (Y s)).getD false else false

def guesses (F : Fin k → Machine) (a Y : ℕ → Tape) (n s : ℕ) : Finset Word :=
  Finset.univ.image fun i => stem (trial (F i) a Y s) n

theorem card (F : Fin k → Machine) (a Y : ℕ → Tape) (n s : ℕ) :
    (guesses F a Y n s).card ≤ k := by
  unfold guesses
  exact Finset.card_image_le.trans (by simp)

theorem length (F : Fin k → Machine) (a Y : ℕ → Tape) (n s : ℕ) {w : Word}
    (hw : w ∈ guesses F a Y n s) : w.length = n := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  exact List.length_ofFn

/-- All machine regions use a common bound m for time and oracle use. -/
def batch (F : Fin k → Machine) (b x : Tape) (n m : ℕ) : Set Tape :=
  ⋃ i, region (F i) b x n m

theorem batch_clopen (F : Fin k → Machine) (b x : Tape) (n m : ℕ) :
    IsClopen (batch F b x n m) :=
  ⟨isClosed_iUnion_of_finite fun i => (region_clopen (F i) b x n m).isClosed,
    isOpen_iUnion fun i => (region_clopen (F i) b x n m).isOpen⟩

theorem batch_mono (F : Fin k → Machine) (b x : Tape) (n : ℕ) :
    Monotone (batch F b x n) :=
  fun _ _ h => iUnion_mono fun i => region_mono (F i) b x n h

theorem batch_positive {μ : Measure Tape} [IsFiniteMeasure μ] {q : ℝ}
    (F : Fin k → Machine) (b x : Tape)
    (hpos : q < μ.real (⋃ i, success (F i) b x)) (n : ℕ) :
    ∃ m, q < μ.real (batch F b x n m) := by
  have hsub : (⋃ i, success (F i) b x) ⊆ ⋃ m, batch F b x n m := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨m,hm⟩ := mem_iUnion.mp (success_subset (F i) b x n hi)
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨i,hm⟩⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (batch_mono F b x n))
  exact (ht.eventually_const_lt (hpos.trans_le (measureReal_mono hsub))).exists

theorem match_batch (F : Fin k → Machine) (b x : Tape) {a : ℕ → Tape}
    (ha : Tendsto a atTop (𝓝 b)) (Y : ℕ → Tape) (n m : ℕ) :
    ∀ᶠ s : ℕ in atTop, Y s ∈ batch F b x n m → stem x n ∈ guesses F a Y n s := by
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m,
    ha.eventually ((isOpen_cylinder _ b m).mem_nhds (self_mem_cylinder _ _))] with s hn hm hs
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  apply congrArg List.ofFn
  funext j
  have hz := (F i).persists hm (hi (a s) hs (Y s) (self_mem_cylinder _ _) j.val j.isLt)
  simp only [trial, j.isLt.trans_le hn, ite_true, hz, Option.getD_some]

/-- One strict probability bound transfers to all prefix lengths,
with starting stages allowed to depend on each length. -/
theorem transfer {μ : Measure Tape} [IsFiniteMeasure μ] {q α : ℝ}
    (F : Fin k → Machine) (b x : Tape)
    (hpos : q < μ.real (⋃ i, success (F i) b x))
    {a Y : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b)) {r : ℕ → ℝ}
    (h0 : r 0 = 0) (hm : Monotone r) (hb : ∀ j, r j < α)
    (ht : Tendsto r atTop (𝓝 α)) (hlaw : ErrorRatio μ α r Y) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, q * (α - r j) <
      ∑' s, part (increment r) (fun t => stem x n ∈ guesses F a Y n t) j s := by
  have hd : ∀ s, 0 ≤ increment r s := fun s => sub_nonneg.mpr (hm (Nat.le_succ s))
  have hs := (increment_sum h0 hm ht).summable
  have hden : ∀ j, 0 < α - r j := fun j => sub_pos.mpr (hb j)
  obtain ⟨m,hq⟩ := batch_positive F b x hpos n
  have hlim := law_of_error h0 hm ht hlaw _ (batch_clopen F b x n m)
  have hmono := share_mono hd hs hden (match_batch F b x ha Y n m)
  filter_upwards [hlim.eventually_const_lt hq, hmono] with j hj hj'
  exact (lt_div_iff₀ (hden j)).mp (hj.trans_le hj')

end
end ForecastList

#print axioms ForecastList.card
#print axioms ForecastList.length
#print axioms ForecastList.batch_clopen
#print axioms ForecastList.batch_mono
#print axioms ForecastList.batch_positive
#print axioms ForecastList.match_batch
#print axioms ForecastList.transfer
