import OMAStatements.S_oeis_a228993

open Filter
open scoped Topology
namespace Kimberling
open OMA.S_oeis_a228993

private noncomputable def trunc : ℕ → (ℕ → ℝ) → ℝ
  | 0, a => a 0
  | n+1, a => a 0 + 1 / trunc n (fun j => a (j+1))

private theorem trunc_eq (n : ℕ) (a : ℕ → ℝ) :
    trunc n a = cfVal ((List.range (n+1)).map a) := by
  induction n generalizing a with
  | zero => simp [trunc,cfVal,List.range_succ]
  | succ n ih =>
    rw [List.range_succ_eq_map (n:=n+1)]
    simp [trunc, ih, cfVal, List.map_map, Function.comp_def]

private theorem trunc_ge (n : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 3 ≤ a i) : 3 ≤ trunc n a := by
  induction n generalizing a with
  | zero => exact ha 0
  | succ n ih =>
    have ht := ih (a:=fun j => a (j+1)) (fun j => ha (j+1))
    exact (ha 0).trans (le_add_of_nonneg_right (by positivity))

private theorem consecutive (n : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 3 ≤ a i) :
    dist (trunc n a) (trunc (n+1) a) ≤ (1/9 : ℝ)^n := by
  induction n generalizing a with
  | zero =>
    have h := ha 1
    simp [trunc]
    exact inv_le_one_of_one_le₀ (by rw [abs_of_pos (by linarith : 0 < a 1)]; linarith)
  | succ n ih =>
    let b := fun j => a (j+1)
    have hb : ∀ j, 3 ≤ b j := fun j => ha (j+1)
    have hu := trunc_ge n hb
    have hv := trunc_ge (n+1) hb
    have hd : 9 ≤ trunc n b * trunc (n+1) b := by nlinarith [mul_le_mul hu hv (by norm_num) (by linarith)]
    have h := ih hb
    change dist (a 0+1/trunc n b) (a 0+1/trunc (n+1) b) ≤ _
    rw [dist_add_left, Real.dist_eq, div_sub_div _ _ (by linarith) (by linarith), abs_div, abs_of_pos (by linarith : 0<trunc n b*trunc (n+1) b)]
    rw [Real.dist_eq] at h
    simp only [one_mul,mul_one] 
    rw [abs_sub_comm (trunc (n+1) b), pow_succ]
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (1/9:ℝ)^n by positivity) (show 0 ≤ trunc n b*trunc (n+1) b-9 by linarith)]

private theorem conv_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (GenContFract.of x).convs n := by
  induction n generalizing x with
  | zero => rw [GenContFract.zeroth_conv_eq_h,GenContFract.of_h_eq_floor]; exact_mod_cast Int.floor_nonneg.mpr hx
  | succ n ih =>
    rw [GenContFract.convs_succ]
    have h := ih _ (inv_nonneg.mpr (Int.fract_nonneg x))
    exact add_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx) (by positivity)

theorem inner_limit {x : ℝ} (hx : 3 ≤ x) :
    Tendsto (fun n => cfVal ((List.range (n+1)).map (fun i => (GenContFract.of x).convs i)))
      atTop (𝓝 (f x)) := by
  let a := (GenContFract.of x).convs
  have hc : ∀ i, 3 ≤ a i := by
    have hf : (3:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    intro i
    cases i with
    | zero => simpa [a, GenContFract.zeroth_conv_eq_h,GenContFract.of_h_eq_floor] using (show (3:ℝ) ≤ (⌊x⌋:ℝ) by exact_mod_cast hf)
    | succ n =>
      change 3 ≤ (GenContFract.of x).convs (n+1)
      rw [GenContFract.convs_succ]
      have ht := conv_nonneg n _ (inv_nonneg.mpr (Int.fract_nonneg x))
      have hf' : (3:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast hf
      exact hf'.trans (le_add_of_nonneg_right (by positivity))
  have h := cauchySeq_of_le_geometric (1/9:ℝ) 1 (by norm_num) (f:=fun n => trunc n a)
    (fun n => by simpa only [one_mul] using consecutive n hc)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete h
  have ex : ∃ b : ℝ, Tendsto (fun n => cfVal ((List.range (n+1)).map (fun i => (GenContFract.of x).convs i))) atTop (𝓝 b) :=
    ⟨b,hb.congr (fun n => trunc_eq n a)⟩
  unfold f
  rw [dif_pos ex]
  exact Classical.choose_spec ex

#print axioms inner_limit
end Kimberling
