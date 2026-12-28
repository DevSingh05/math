import InterlaceWeights
import Padding
namespace InterlaceCount
open ProgressionWord Finset Real
open scoped Classical
noncomputable section

def B : ℝ := 12528/10000
def C (A D : ℝ) := 10000*(A+20*D)

/-- The lower bound allows the factor 2999/3000 for mass loss. -/
theorem compare {I z e A D : ℝ}
    (hi : 0 ≤ I) (hz : 0 ≤ z) (he : 0 ≤ e) (_ha : 0 ≤ A) (hd : 0 ≤ D)
    (lo : (6842/1000)*(2999/3000)*z ≤ 2*π^2*I+A*e)
    (up : (99999/100000)*I ≤ B^2/4*(88297/100000)*z+D*e) :
    z ≤ C A D * e := by
  have hp : π^2 < 987/100 := by nlinarith [Real.pi_pos,Real.pi_lt_d20]
  have hp' := mul_le_mul_of_nonneg_right hp.le hi
  unfold C
  unfold B at up
  linarith only [lo,up,hp',hz,mul_nonneg _ha he,mul_nonneg hd he]

/-- The two hypotheses are the analytic comparisons for the weighted sum.
    Everything after them uses actual sums and internal positions. -/
theorem count {x : ℕ → ℝ} {K N X : ℕ} {A D : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hx : ProductShadow.countConstant (C A D) B < (X:ℝ))
    (estimates : ∀ Y U : ℝ, 1 ≤ U → U ≤ Y → 2*Y ≤ X →
      ∃ I : ℝ, 0 ≤ I ∧
        (6842/1000)*(2999/3000)*log (Y/U) ≤ 2*π^2*I+A*(1+excess x N K X B Y/U) ∧
        (99999/100000)*I ≤ B^2/4*(88297/100000)*log (Y/U)+D*(1+excess x N K X B Y/U)) :
    ((X:ℝ)/(16*ProductShadow.countConstant (C A D) B)) ^ ((1:ℝ)/4) ≤
      (((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
        (12528/10000)*√(q:ℝ) < |apSum x a q m|).card:ℝ) := by
  have hsets : ((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
      (12528/10000)*√(q:ℝ) < |apSum x a q m|) = exceptional x N K X B := by
    ext q
    rw [mem_filter,mem_Icc,exceptional_iff]
    rfl
  rw [hsets]
  apply fourth_root hK hn (by unfold B; norm_num) (by unfold C; positivity) hx
  intro Y U hu hy hxy
  obtain ⟨I,hi,lo,up⟩ := estimates Y U hu hy hxy
  have hu' : 0 < U := by linarith
  have hn' : 0 ≤ excess x N K X B Y := by
    unfold excess
    exact sum_nonneg fun _ _ => by positivity
  exact compare hi (Real.log_nonneg ((one_le_div hu').mpr hy)) (by positivity) ha hd lo up
end
end InterlaceCount
