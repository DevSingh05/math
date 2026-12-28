import Main
namespace Passage
open Real

def Proposed (H s : ℝ) : Prop := ∀ h : ℝ, 0 < h → h ≤ H → Cost h s
def Works (H s : ℝ) : Prop := ∀ h x u v : ℝ, 0 < h → h ≤ H →
   x^2+h^2 ≤ 1 → (1-x)^2+h^2 ≤ 1 → 0 ≤ v → u^2+v^2 ≤ 1 →
   StrictFit x h u v s

theorem accept {H A s : ℝ} (hc : A^2+H^2 = 1) (ha : 0 < A)
    (hs : 0 < s) (slope : 3*H^2 < A^2)
    (b : 2*s*H < 1) (v : 3*s^2 < 4)
    (cert : 3*(s*A)^2 < (2-s*H)^2) :
    Proposed H s ∧ Works H s := by
  have hr : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have pr : 0 < √3 := by positivity
  have t : √3*H ≤ A := by
    have m : (√3*H)^2 < A^2 := by rw [mul_pow,hr]; exact slope
    nlinarith
  have cc : s*(√3*A+H)<2 := by
    have m : (√3*(s*A))^2 < (2-s*H)^2 := by rw [mul_pow,hr]; exact cert
    have n : √3*(s*A) < 2-s*H := by nlinarith
    linarith
  have ok : Proposed H s := by
    intro h p q k a z hk pa ia iz
    have w := support hr pr hc ha p q t k a z hk pa ia iz
    linarith only [cc,mul_le_mul_of_nonneg_left w hs.le]
  refine ⟨ok,?_⟩
  intro h x u w p q l r hw hd
  exact fit p hs l r hw hd (ok h p q)
    (by linarith [mul_le_mul_of_nonneg_left q hs.le]) v

/-- The equilateral plug shadow on the end wall disproves the
proposed uniform cost inequality. No claim about other passages. -/
theorem reject {H A s : ℝ} (hc : A^2+H^2 = 1) (ha : 0 < A)
    (hs : 0 < s) (ph : 0 < H)
    (cert : (2-s*H)^2 ≤ 3*(s*A)^2) : ¬Proposed H s := by
  intro h
  have hr : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have pr : 0 < √3 := by positivity
  have bad := h H ph le_rfl A (√3/2) (1/2) hc.le (by positivity)
    (by nlinarith) (by nlinarith)
  have n : √3*(s*A) < 2-s*H := by linarith
  have f := mul_self_lt_mul_self (show 0 ≤ √3*(s*A) by positivity) n
  nlinarith [congrArg (fun x => x*(s*A)^2) hr]

theorem comparison : (2*√3 - √6 : ℝ) < 1014612/1000000 ∧
    (2*√3 - √6 : ℝ)^2 < 102945/100000 := by
  have h1 : 0 ≤ √3 := Real.sqrt_nonneg _
  have h2 : 0 ≤ √6 := Real.sqrt_nonneg _
  have h3 : (√3)^2=3 := Real.sq_sqrt (by norm_num)
  have h4 : (√6)^2=6 := Real.sq_sqrt (by norm_num)
  have u : √3 < 173205081/100000000 := by nlinarith
  have l : 244948974/100000000 < √6 := by nlinarith
  have lo : 0 < 2*√3-√6 := by nlinarith
  have hi : 2*√3-√6 < 1014612/1000000 := by linarith
  exact ⟨hi, by nlinarith⟩

end Passage
