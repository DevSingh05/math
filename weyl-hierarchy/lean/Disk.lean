import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Image of an anisotropic complex box under the first quadratic Weyl
invariant. The lower estimate is an inclusion of a whole disk, allowing
arbitrary phases and a zero background. -/
noncomputable section
namespace Weyl.Disk

abbrev V := Fin 5 → ℂ

def invariant (b : V) : ℂ := b 0 * b 4 - 4 * b 1 * b 3 + 3 * (b 2)^2

def box (R h : ℝ) (x : V) : Prop := ∀ i, ‖x i‖ ≤ R * h^i.val

def weight (b : V) (h : ℝ) : ℝ :=
  max ‖b 4‖ (max (h*‖b 3‖) (max (h^2*‖b 2‖) (max (h^3*‖b 1‖) (h^4*‖b 0‖))))

def gradient (b x : V) : ℂ :=
  x 0 * b 4 + x 4 * b 0 - 4 * (x 1 * b 3 + x 3 * b 1) + 6 * (x 2 * b 2)

theorem expansion (b x : V) :
    invariant (b+x) - invariant b = gradient b x + invariant x := by
  simp only [invariant, gradient, Pi.add_apply]
  ring

theorem max_bounds (b : V) (h : ℝ) {L : ℝ} :
    weight b h ≤ L ↔ ‖b 4‖ ≤ L ∧ h*‖b 3‖ ≤ L ∧ h^2*‖b 2‖ ≤ L ∧
      h^3*‖b 1‖ ≤ L ∧ h^4*‖b 0‖ ≤ L := by
  simp only [weight, max_le_iff]

theorem linear_bound (b : V) {x : V} {R h : ℝ} (hr : 0 ≤ R) (hx : box R h x) :
    ‖gradient b x‖ ≤ 16 * (R * weight b h) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := (max_bounds b h).mp le_rfl
  have pair (i j : Fin 5) (ha : h^i.val * ‖b j‖ ≤ weight b h) :
      ‖x i * b j‖ ≤ R * weight b h := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left ha hr))
  have p0 := pair 0 4 (by simpa using h0)
  have p1 := pair 1 3 (by simpa using h1)
  have p2 := pair 2 2 h2
  have p3 := pair 3 1 h3
  have p4 := pair 4 0 h4
  unfold gradient
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul (4:ℂ),norm_mul (6:ℂ)]
  norm_num
  rw [norm_mul] at p2
  linarith [norm_add_le (x 0*b 4) (x 4*b 0), norm_add_le (x 1*b 3) (x 3*b 1)]

theorem quadratic_bound {x : V} {R h : ℝ} (hx : box R h x) :
    ‖invariant x‖ ≤ 8 * (R^2*h^4) := by
  have pair (i j : Fin 5) (ha : i.val+j.val = 4) :
      ‖x i*x j‖ ≤ R^2*h^4 := by
    rw [norm_mul]
    apply (mul_le_mul (hx i) (hx j) (norm_nonneg _) ((norm_nonneg _).trans (hx i))).trans
    rw [mul_mul_mul_comm,← pow_add,ha,sq R]
  have p0 := pair 0 4 rfl
  have p1 := pair 1 3 rfl
  have p2 := pair 2 2 rfl
  unfold invariant
  rw [mul_assoc (4:ℂ),sq (x 2)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul (4:ℂ),norm_mul (3:ℂ)]
  norm_num
  rw [norm_mul] at p0 p1 p2
  linarith

theorem upper (b : V) {x : V} {R h : ℝ} (hr : 0 ≤ R) (hx : box R h x) :
    ‖invariant (b+x) - invariant b‖ ≤ 16 * (R * weight b h) + 8 * (R^2*h^4) := by
  rw [expansion]
  exact (norm_add_le _ _).trans (add_le_add (linear_bound b hr hx) (quadratic_bound hx))

theorem opposite (a b : ℂ) : ‖b‖ ≤ ‖a+b‖ ∨ ‖b‖ ≤ ‖a-b‖ := by
  have h := norm_sub_le (a+b) (a-b)
  rw [show (a+b)-(a-b)=2*b by ring,norm_mul] at h
  norm_num at h
  by_cases ha : ‖b‖ ≤ ‖a+b‖
  · exact Or.inl ha
  · exact Or.inr (by linarith)

theorem solve {R : ℝ} {a y : ℂ} (hr : 0 ≤ R) (hy : ‖y‖ ≤ R * ‖a‖) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ a*z = y := by
  by_cases ha : a=0
  · subst a
    simp at hy
    exact ⟨0, by simpa, by simp [hy]⟩
  exact ⟨y/a, by rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr hy,
    mul_div_cancel₀ _ ha⟩

/-- Each noncentral coordinate is itself a null line. -/
theorem axes (b : V) {R h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h)
    (y : ℂ) (hy : ‖y‖ ≤ R * ‖b 4‖ ∨ ‖y‖ ≤ R * (h*‖b 3‖) ∨
      ‖y‖ ≤ R * (h^3*‖b 1‖) ∨ ‖y‖ ≤ R * (h^4*‖b 0‖)) :
    ∃ x, box R h x ∧ invariant (b+x) - invariant b = y := by
  rcases hy with h0|h1|h3|h4
  · obtain ⟨z,hz,rfl⟩ := solve hr h0
    refine ⟨![z,0,0,0,0],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> first | exact hz | positivity
    · simp [invariant]; ring
  · have hy' : ‖y‖ ≤ (R*h)*‖-4*b 3‖ := by
      rw [norm_mul,norm_neg]
      norm_num
      linarith [show 0 ≤ R * (h * ‖b 3‖) by positivity]
    obtain ⟨z,hz,rfl⟩ := solve (by positivity) hy'
    refine ⟨![0,z,0,0,0],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> first | exact hz | positivity
    · simp [invariant]; ring
  · have hy' : ‖y‖ ≤ (R*h^3)*‖-4*b 1‖ := by
      rw [norm_mul,norm_neg]
      norm_num
      linarith [show 0 ≤ R * (h^3 * ‖b 1‖) by positivity]
    obtain ⟨z,hz,rfl⟩ := solve (by positivity) hy'
    refine ⟨![0,0,0,z,0],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> first | exact hz | positivity
    · simp [invariant]; ring
  · rw [← mul_assoc] at h4
    obtain ⟨z,hz,rfl⟩ := solve (by positivity) h4
    refine ⟨![0,0,0,0,z],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> first | exact hz | positivity
    · simp [invariant]; ring

/-- A central variation alone has a quadratic term. Two null lines
produce opposite central slopes, so at least one has large total slope. -/
theorem middle (b : V) {R h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h)
    (y : ℂ) (hy : ‖y‖ ≤ R * (h^2*‖b 2‖)) :
    ∃ x, box R h x ∧ invariant (b+x) - invariant b = y := by
  let A := b 4 - 3*(h:ℂ)^4/4*b 0
  let B := 3*(h:ℂ)^2*b 2
  have hy' : ‖y‖ ≤ R*‖B‖ := by
    simp [B,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
    linarith [norm_nonneg y]
  obtain ⟨e,he,ha⟩ : ∃ e : ℂ, e^2 = 1 ∧ ‖B‖ ≤ ‖A+e*B‖ := by
    rcases opposite A B with h'|h'
    · exact ⟨1,by norm_num,by simpa using h'⟩
    · exact ⟨-1,by norm_num,by simpa [sub_eq_add_neg] using h'⟩
  obtain ⟨z,hz,hz'⟩ := solve hr (hy'.trans (mul_le_mul_of_nonneg_left ha hr))
  have he' : ‖e‖ = 1 := by
    have h2 := congrArg norm he
    rw [norm_pow,norm_one] at h2
    nlinarith [norm_nonneg e]
  refine ⟨![z,0,e*(h:ℂ)^2*z/2,0,-3*(h:ℂ)^4*z/4],?_,?_⟩
  · intro i
    have h2 := mul_le_mul_of_nonneg_left hz (sq_nonneg h)
    have h4 := mul_le_mul_of_nonneg_left hz (show 0 ≤ h^4 by positivity)
    have hp2 : 0 ≤ h^2 * ‖z‖ := by positivity
    have hp4 : 0 ≤ h^4 * ‖z‖ := by positivity
    fin_cases i <;> norm_num [norm_mul,norm_pow,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hh,he'] <;>
      first | exact hz | positivity | linarith
  · rw [← hz']
    simp [invariant,A,B]
    linear_combination 3*(h:ℂ)^4*z^2/4 * he

theorem linear_disk (b : V) {R h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h)
    (y : ℂ) (hy : ‖y‖ ≤ R * weight b h) :
    ∃ x, box R h x ∧ invariant (b+x) - invariant b = y := by
  by_cases hm : ‖y‖ ≤ R * (h^2*‖b 2‖)
  · exact middle b hr hh y hm
  apply axes b hr hh y
  simp only [weight,mul_max_of_nonneg _ _ hr,le_max_iff] at hy
  tauto

theorem quadratic_disk (b : V) {R h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h)
    (y : ℂ) (hy : ‖y‖ ≤ R^2*h^4/2) :
    ∃ x, box R h x ∧ invariant (b+x) - invariant b = y := by
  by_cases h4 : R*h^4/2 ≤ ‖b 4‖
  · apply axes b hr hh y
    exact Or.inl (hy.trans (by linarith [mul_le_mul_of_nonneg_left h4 hr]))
  obtain ⟨w,hw,ha⟩ : ∃ w : ℂ, ‖w‖ = R ∧ R ≤ ‖b 0+w‖ := by
    have hn : ‖(R:ℂ)‖ = R := by simp [abs_of_nonneg hr]
    rcases opposite (b 0) (R:ℂ) with h'|h'
    · exact ⟨R, hn, hn.ge.trans h'⟩
    · exact ⟨-R, by simp [abs_of_nonneg hr], by simpa [abs_of_nonneg hr,sub_eq_add_neg] using h'⟩
  have hw4 : ‖y-b 4*w‖ ≤ R*h^4 * ‖b 0+w‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,hw]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h4) hr,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ R*h^4 by positivity)]
  obtain ⟨z,hz,hat⟩ := solve (by positivity) hw4
  refine ⟨![w,0,0,0,z],?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> first | exact hw.le | exact hz | positivity
  · simp [invariant]
    linear_combination hat

/-- A disk contained in the exact image and the enclosing disk.
No condition on the background or its quadratic invariant is needed. -/
theorem sandwich (b : V) {R h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h) :
    let L := weight b h
    (∀ y : ℂ, ‖y‖ ≤ (R*L+R^2*h^4)/3 →
      ∃ x, box R h x ∧ invariant (b+x) - invariant b = y) ∧
    (∀ x, box R h x →
      ‖invariant (b+x) - invariant b‖ ≤ 16*(R*L+R^2*h^4)) := by
  dsimp only
  constructor
  · intro y hy
    by_cases hlin : ‖y‖ ≤ R * weight b h
    · exact linear_disk b hr hh y hlin
    exact quadratic_disk b hr hh y (by linarith)
  · intro x hx
    exact (upper b hr hx).trans (by linarith [show 0 ≤ R^2*h^4 by positivity])

#print axioms expansion
#print axioms max_bounds
#print axioms linear_bound
#print axioms quadratic_bound
#print axioms upper
#print axioms opposite
#print axioms solve
#print axioms axes
#print axioms middle
#print axioms linear_disk
#print axioms quadratic_disk
#print axioms sandwich
end Weyl.Disk
