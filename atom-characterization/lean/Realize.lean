import Success
import Functional
import Tight
import Lists

/-!
# From a table law to an atom

The statistical and geometric parts are composed here. The theorem takes
the complexity median, the bounded-list decoding implication and the
two applications of the error-ratio theorem as explicit inputs. The
effectiveness of the tests and machines is a separate argument.
-/
open MeasureTheory PiNat Set Filter Topology Realization TableForecast TightTables
open scoped ENNReal
noncomputable section
namespace Realize

def bits (F : Machine) (a Y : ℕ → Tape) (s i : ℕ) : Bool :=
  if i < s then (F.run s i (a s) (Y s)).getD false else false

def data (F : Machine) (a Y : ℕ → Tape) (u v : ℕ → ℕ) : Data :=
  ⟨bits F a Y,u,v⟩

theorem extend (F : Machine) (a Y : ℕ → Tape) (x : Tape) {l s : ℕ}
    (h : List.IsPrefix (stem x l) (forecast F a Y s)) :
    bits F a Y s ∈ cylinder x l := by
  have hle := h.length_le
  rw [forecast_length] at hle
  simp only [stem,List.length_ofFn] at hle
  have he := List.prefix_iff_eq_take.mp h
  intro i hi
  have hj : i < s := lt_of_lt_of_le hi hle
  have heq := congrArg (fun w : Word => w[i]?) he
  simpa [bits,stem,forecast,List.getElem?_take,hi,hj] using heq.symm

theorem forecast_success (F : Machine) (a Y : ℕ → Tape) (x : Tape)
    (u v : ℕ → ℕ) {β : ℝ} (hd : HasSum (data F a Y u v).d β)
    {p : ℝ}
    (h : ∀ l, ∀ᶠ n : ℕ in atTop,
        p * (β - ∑ i ∈ Finset.range n, (data F a Y u v).d i) <
          ∑' j, part (data F a Y u v).d
            (fun i => List.IsPrefix (stem x l) (forecast F a Y i)) n j) :
    Forecast.success (data F a Y u v) x β p := by
  classical
  let d := (data F a Y u v).d
  have hn (j : ℕ) : 0 ≤ d j := by unfold d Data.d; positivity
  intro l
  filter_upwards [h l] with n hh
  let P (i : ℕ) := List.IsPrefix (stem x l) (forecast F a Y i)
  have hs := part_summable hn hd.summable P n
  have hz : (∑ j ∈ Finset.range n, part d P n j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [part, not_le.mpr (Finset.mem_range.mp hj), false_and, ite_false]
  have hsum := hs.sum_add_tsum_nat_add n
  rw [hz,zero_add] at hsum
  have bound (j : ℕ) : 0 ≤ Forecast.agrees (data F a Y u v) x l (j+n) ∧
      Forecast.agrees (data F a Y u v) x l (j+n) ≤ d (j+n) := by
    unfold Forecast.agrees
    rw [indicator_apply]
    split
    · exact ⟨hn _,le_rfl⟩
    · exact ⟨le_rfl,hn _⟩
  have hsum' : Summable (fun j => Forecast.agrees (data F a Y u v) x l (j+n)) :=
    Summable.of_nonneg_of_le (fun j => (bound j).1) (fun j => (bound j).2)
      (summable_nat_add_iff n |>.mpr hd.summable)
  apply hh.le.trans
  rw [← hsum]
  apply ((summable_nat_add_iff n).mpr hs).tsum_le_tsum _ hsum'
  intro j
  unfold part
  split
  · rename_i hP
    have he : (data F a Y u v).steps (j+n) ∈ cylinder x l := extend F a Y x hP.2
    exact le_of_eq (Set.indicator_of_mem he (fun _ => d (j+n))).symm
  · exact (bound j).1

variable {μ fairCoin : Measure Tape} [IsProbabilityMeasure μ] [IsProbabilityMeasure fairCoin]

/-- The good tables need not share an algorithm for computing the target. -/
theorem atom_of_tables (K : ℕ → ℕ) (R : ℕ → ℕ → Set Tape)
    (hm : ∀ n l, MeasurableSet (R n l))
    (hv : ∀ᵐ y ∂μ, valid R K y) (c : ℕ)
    (hmed : ∀ n l, (2 : ℝ≥0∞)⁻¹ < μ (R n l) → K n ≤ l + c)
    (x b : Tape) (F : ℕ → Machine)
    (hdecode : ∀ y, valid R K y → (∀ n, first R y n ≤ K n) →
      (∀ N, ∃ n ≥ N, K n ≤ first R y n + c) → ∃ i, y ∈ success (F i) b x)
    (a Y : ℕ → Tape) (ha : Tendsto a atTop (𝓝 b))
    (u v : ℕ → ℕ) (β : ℝ) (hb : β ≤ 1)
    (r : ℕ → ℝ) (h0 : r 0 = 0) (hmon : Monotone r) (hbelow : ∀ n, r n < β)
    (ht : Tendsto r atTop (𝓝 β)) (hlaw : ErrorRatio μ β r Y)
    (hdy : ∀ j, increment r j = (u j : ℝ) * (1/2:ℝ)^(v j))
    (hf : CylinderSplit.Fair fairCoin)
    (hx : ∀ i, x ∉ ⋂ k, test fairCoin (data (F i) a Y u v) k)
    (σ : ℕ → ℕ → Measure Tape) [∀ i k, IsFiniteMeasure (σ i k)] (ρ : Measure Tape)
    (hr : ∀ i k l, Tendsto (ratio fairCoin (data (F i) a Y u v) β k (cylinder x l))
      atTop (𝓝 ((σ i k).real (cylinder x l))))
    (habs : ∀ i k, σ i k ≪ ρ) :
    (∃ i j, 0 < σ i j {x}) ∧ 0 < ρ {x} := by
  have good := median μ R K hm hv c hmed
  have hpos : μ (⋃ i, success (F i) b x) ≠ 0 := by
    refine ne_of_gt ((ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).trans_le
      (good.trans (measure_mono ?_)))
    exact fun y hy => mem_iUnion.mpr (hdecode y hy.1 hy.2.1 hy.2.2)
  obtain ⟨i,q,hq,_,h⟩ := fixed_machine_error b x F hpos ha h0 hmon hbelow ht hlaw
  let D := data (F i) a Y u v
  have he : D.d = increment r := funext fun j => (hdy j).symm
  have hd : HasSum D.d β := he.symm ▸ increment_sum h0 hmon ht
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, D.d j) = r n := by
    rw [he]
    simp only [increment,Finset.sum_range_sub,h0,sub_zero]
  have hsuccess : Forecast.success D x β q := by
    apply forecast_success _ _ _ _ _ _ hd
    intro l
    filter_upwards [h l] with n hn
    change (q:ℝ) * (β - ∑ j ∈ Finset.range n, D.d j) <
      ∑' j, part D.d (fun t => List.IsPrefix (stem x l) (forecast (F i) a Y t)) n j
    rw [hsum,he]
    exact hn
  have htail (n : ℕ) : 0 < β - ∑ j ∈ Finset.range n, D.d j := by
    rw [hsum]
    exact sub_pos.mpr (hbelow n)
  obtain ⟨⟨j,hj⟩,hρ⟩ := Forecast.atom hf hd hb htail hsuccess (Rat.cast_pos.mpr hq) (hx i)
    (σ i) ρ (hr i) (habs i)
  refine ⟨⟨i,j,pos_iff_ne_zero.mpr ?_⟩,hρ⟩
  intro hz
  rw [measureReal_def,hz,ENNReal.toReal_zero] at hj
  exact (not_lt_of_ge hj) (mul_pos (by unfold scale; positivity) (Rat.cast_pos.mpr hq))

#print axioms extend
#print axioms forecast_success
#print axioms atom_of_tables
end Realize
