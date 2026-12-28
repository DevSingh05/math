import ChargeWeights
import NewMargin
import Padding

/-!
# From the two analytic estimates to a count of steps

The estimates use the same nonnegative I at each scale. They are
hypotheses. The optional second formulation keeps all thirty upper
inequalities separate.
-/
namespace NewCount
open ProgressionWord Finset Real ChargeWeights
open scoped Classical
noncomputable section

def B : ℝ := 125661/100000
def C (A D : ℝ) : ℝ := 1000000*(A+20*D)

theorem compare {I z ε A D : ℝ}
    (hi : 0 ≤ I) (hz : 0 ≤ z) (he : 0 ≤ ε) (_ha : 0 ≤ A) (hd : 0 ≤ D)
    (lo : (27393/4000)*(1499999/1500000)*z ≤ 2*π^2*I+A*ε)
    (up : (99999/100000)*I ≤ B^2/4*(878828/1000000)*z+D*ε) :
    z ≤ C A D * ε := by
  have hp : π^2 < 986960441/100000000 := by nlinarith [Real.pi_pos, Real.pi_lt_d20]
  have hp' := mul_le_mul_of_nonneg_right hp.le hi
  unfold C
  unfold B at up
  linarith only [lo, up, hp', hz, mul_nonneg _ha he, mul_nonneg hd he]

variable {x : ℕ → ℝ} {K N X : ℕ} {A D : ℝ}

def Estimates (x : ℕ → ℝ) (N K X : ℕ) (A D : ℝ) : Prop :=
  ∀ Y U : ℝ, 1 ≤ U → U ≤ Y → 2*Y ≤ X →
    ∃ I : ℝ, 0 ≤ I ∧
      (27393/4000)*(1499999/1500000)*log (Y/U) ≤ 2*π^2*I+A*(1+excess x N K X B Y/U) ∧
      (99999/100000)*I ≤ B^2/4*(878828/1000000)*log (Y/U)+D*(1+excess x N K X B Y/U)

theorem logarithmic (ha : 0 ≤ A) (hd : 0 ≤ D) (estimates : Estimates x N K X A D)
    (Y U : ℝ) (hu : 1 ≤ U) (hy : U ≤ Y) (hxy : 2*Y ≤ X) :
    log (Y/U) ≤ C A D * (1+excess x N K X B Y/U) := by
  obtain ⟨I,hi,lo,up⟩ := estimates Y U hu hy hxy
  have hu' : 0 < U := by linarith
  have hn' : 0 ≤ excess x N K X B Y := by
    unfold excess
    exact sum_nonneg fun _ _ => by positivity
  exact compare hi (Real.log_nonneg ((one_le_div hu').mpr hy)) (by positivity) ha hd lo up

/-- The witnesses have length between q and Kq and use positions below N. -/
theorem count (ha : 0 ≤ A) (hd : 0 ≤ D) (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hx : ProductShadow.countConstant (C A D) B < (X:ℝ))
    (estimates : Estimates x N K X A D) :
    ((X:ℝ)/(16*ProductShadow.countConstant (C A D) B)) ^ ((1:ℝ)/4) ≤
      (((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
        (125661/100000)*√(q:ℝ) < |apSum x a q m|).card:ℝ) := by
  have hsets : ((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
      (125661/100000)*√(q:ℝ) < |apSum x a q m|) = exceptional x N K X B := by
    ext q
    rw [mem_filter, mem_Icc, exceptional_iff]
    rfl
  rw [hsets]
  exact fourth_root hK hn (by unfold B; norm_num) (by unfold C; positivity) hx
    (logarithmic ha hd estimates)

theorem infinite_count (ha : 0 ≤ A) (hd : 0 ≤ D) (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hx : ProductShadow.countConstant (C A D) B < (X:ℝ))
    (estimates : Estimates x N K X A D) :
    ((X:ℝ)/(16*ProductShadow.countConstant (C A D) B)) ^ ((1:ℝ)/4) ≤
      (((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧
        (125661/100000)*√(q:ℝ) < |apSum x a q m|).card:ℝ) :=
  infinite_fourth_root hK hn (by unfold B; norm_num) (by unfold C; positivity) hx
    (logarithmic ha hd estimates)

/-- In this version the rows are scaled by log (Y/U). The last hypothesis
    inside the existential is the upper transfer before assembling the rows. -/
theorem count_of_rows (ha : 0 ≤ A) (hd : 0 ≤ D) (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hx : ProductShadow.countConstant (C A D) B < (X:ℝ))
    (inputs : ∀ Y U : ℝ, 1 ≤ U → U ≤ Y → 2*Y ≤ X →
      ∃ (I E z₁ z₂ : ℝ) (v d q : ℕ → ℝ), 0 ≤ I ∧ 0 ≤ E ∧ E ≤ log (Y/U)/1000000 ∧
        Rows v d q z₁ z₂ (log (Y/U)) E ∧
        (27393/4000)*(1499999/1500000)*log (Y/U) ≤ 2*π^2*I+A*(1+excess x N K X B Y/U) ∧
        (99999/100000)*I ≤
          B^2/4*(grouped v d z₁ z₂ + 76091/7776000*(log (Y/U)+E)) +
          D*(1+excess x N K X B Y/U)) :
    ((X:ℝ)/(16*ProductShadow.countConstant (C A D) B)) ^ ((1:ℝ)/4) ≤
      (((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
        (125661/100000)*√(q:ℝ) < |apSum x a q m|).card:ℝ) := by
  apply count ha hd hK hn hx
  intro Y U hu hy hxy
  obtain ⟨I,E,z₁,z₂,v,d,q,hi,he,hε,rows,lo,up⟩ := inputs Y U hu hy hxy
  have hz : 0 ≤ log (Y/U) := Real.log_nonneg ((one_le_div (by linarith : 0 < U)).mpr hy)
  refine ⟨I, hi, lo, up.trans (add_le_add ?_ le_rfl)⟩
  rw [mul_assoc (B^2/4)]
  exact mul_le_mul_of_nonneg_left (upper rows hz he hε) (by positivity)

end
end NewCount

#print axioms NewCount.compare
#print axioms NewCount.logarithmic
#print axioms NewCount.count
#print axioms NewCount.count_of_rows
#print axioms NewCount.infinite_count
