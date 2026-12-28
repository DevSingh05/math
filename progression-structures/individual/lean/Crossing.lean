import Mathlib.Tactic

/-! Crossing and quantitative probability estimates in Range.tex. -/
namespace Crossing

/-- A Lipschitz approximation that crosses the threshold forces an interval
of near-threshold values or large pointwise errors. -/
theorem interval {u v : ℝ → ℝ} {a b δ M t : ℝ}
    (hv : Continuous v) (hM : 0 < M) (hδ : 0 < δ)
    (lip : ∀ x y, |v x - v y| ≤ 6*M*|x-y|)
    (ha : u a ≤ t - δ) (hb : t+δ ≤ u b)
    (ea : |u a - v a| ≤ δ/2) (eb : |u b - v b| ≤ δ/2) :
    ∃ c : ℝ, v c = t ∧ ∀ x : ℝ, |x-c| ≤ δ/(12*M) →
      |u x - t| < δ ∨ δ^2/4 ≤ (u x-v x)^2 := by
  have ta : v a ≤ t := by linarith [(abs_le.mp ea).1]
  have tb : t ≤ v b := by linarith [(abs_le.mp eb).2]
  obtain ⟨c,hc⟩ := intermediate_value_univ a b hv (show t ∈ Set.Icc (v a) (v b) from ⟨ta,tb⟩)
  refine ⟨c,hc,?_⟩
  intro x hx
  have hs : |v x - t| ≤ δ/2 := by
    have hh := lip x c
    rw [hc] at hh
    linarith [(le_div_iff₀ (show 0 < 12*M by positivity)).mp hx]
  by_cases h : |u x - t| < δ
  · exact Or.inl h
  right
  have hh : δ/2 ≤ |u x - v x| := by
    linarith [abs_sub_le (u x) (v x) t]
  have hp := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs] at hp
  linarith

/-- Endpoints that disagree after an independent redraw on the selected
subspace, except for the losses near the cut and at the two endpoints. -/
theorem retained {p near left right good : ℝ} (h : p ≤ 2*near+left+right+good)
    (hn : near ≤ p/4) (hl : left ≤ p/8) (hr : right ≤ p/8) : p/4 ≤ good := by
  linarith

/-- Combining normalized crossing length with a squared-error budget. -/
theorem absorb {prob δ M c err : ℝ} (hd : 0 < δ) (hm : 0 < M)
    (h : c*δ/M ≤ prob + 4*err/δ^2)
    (he : 8*M*err ≤ c*δ^3) : c*δ/(2*M) ≤ prob := by
  have hh : 4*err/δ^2 ≤ c*δ/(2*M) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  linarith [show c*δ/M=2*(c*δ/(2*M)) by ring]

/-- The two positive exponent margins after allowing for logarithmic factors. -/
theorem exponents {ε : ℝ} (he : 0 < ε) :
    3 < (18+ε/3)*(5/3-3/2) ∧ 1+(18+ε/3)*(3/2) < 28+ε := by
  constructor <;> linarith

/-- The geometric mean choice of the lattice parameter balances the two cases. -/
theorem lattice {B T k : ℝ} (hb : 0 < B) (hB : B^6=Real.sqrt k*T) :
    min (B^4) (Real.sqrt k*T / B^2) = B^4 := by
  rw [← hB]
  have eq : B^6 / B^2 = B^4 := by
    field_simp
  simp [eq]

end Crossing
#print axioms Crossing.interval
#print axioms Crossing.retained
#print axioms Crossing.absorb
#print axioms Crossing.exponents
#print axioms Crossing.lattice
