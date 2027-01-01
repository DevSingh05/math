import Main

/-!
# A pure limit gives finite positive certificates relative to its clock

The interval collection uses the labels and clock alone. Neither the
sets in the avoidance hypothesis nor their enumerations require x.
-/
open MeasureTheory Set Filter Topology PiNat TableForecast
noncomputable section
namespace Pure

def single (Y : ℕ → Tape) (n s : ℕ) : Finset Word := {stem (Y s) n}

theorem single_mem (Y : ℕ → Tape) (x : Tape) (n s : ℕ) :
    stem x n ∈ single Y n s ↔ Y s ∈ cylinder x n := by
  rw [single, Finset.mem_singleton]
  exact ⟨fun h => Narrow.same h.symm, fun h => congrArg List.ofFn
    (funext fun i : Fin n => (h i.val i.isLt).symm)⟩

theorem pure_point {t : ℕ → ℚ} {z : ℝ} {ε : ℕ → ℚ} {Y : ℕ → Tape}
    (ht : Monotone t) (h0 : t 0 = 0) (hb : ∀ i, (t i : ℝ) < z)
    (htop : z ≤ 1) (hz : ∀ p : ℚ, (p : ℝ) ≠ z)
    (hlim : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 z))
    (he0 : ∀ n, 0 < ε n) (he : ∀ n, ε n ≤ 1/2)
    (hsm : Summable fun n => (ε n : ℝ))
    (ha : avoids z (failure (fun _ => t) (single Y) ε 1))
    (x : Tape) (hlaw : ErrorRatio (Measure.dirac x) z (fun i => (t i : ℝ)) Y) :
    Recover.decodes (readings (fun _ => t) (single Y) ε (fun _ => z)) x := by
  have hlo (i : ℕ) : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have hhi (i : ℕ) : t i ≤ 1 := by exact_mod_cast (hb i).le.trans htop
  apply single_clock ht hlo hhi he0 he hsm (fun _ _ => by simp [single]) hz hb ha
  refine Eventually.of_forall fun n => ?_
  have hm : Monotone (fun i => (t i : ℝ)) := fun _ _ h => Rat.cast_le.mpr (ht h)
  have ht' := law_of_error (by simp [h0]) hm hlim hlaw _ (Prefix.clopen_cylinder x n)
  have hmass : (Measure.dirac x).real (cylinder x n) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ (Prefix.clopen_cylinder x n).isOpen.measurableSet]
  rw [hmass] at ht'
  have hlt : 1 - (ε n : ℝ) < 1 := sub_lt_self _ (Rat.cast_pos.mpr (he0 n))
  obtain ⟨j,hj⟩ := (ht'.eventually_const_lt hlt).exists
  refine ⟨j,?_⟩
  have heq : (fun i => stem x n ∈ single Y n i) = (fun i => Y i ∈ cylinder x n) :=
    funext fun i => propext (single_mem Y x n i)
  rw [heq]
  exact (lt_div_iff₀ (sub_pos.mpr (hb j))).mp hj

#print axioms single_mem
#print axioms pure_point
end Pure
