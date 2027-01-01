import Jets
import Spectrum
import Disk
import Roots

/-! Physical coordinate boxes, their exact relation to scaled array
bounds, the weakest row and consequences for invariants. -/
open Weyl.Jets Weyl.Spectrum
noncomputable section
namespace Weyl.Realize

def weigh {n : ℕ} (t h : ℝ) (x : J n) : J n :=
  fun k j => ((t^k.val / h^j.val : ℝ) : ℂ) * x k j

def box {n : ℕ} (t h R : ℝ) (x : J n) : Prop :=
  ∀ k j, t^k.val * ‖x k j‖ ≤ R * h^j.val

theorem exactly {n : ℕ} {t h R : ℝ} (ht : 0 < t) (hh : 0 < h) (hr : 0 ≤ R)
    (x : J n) : ‖weigh t h x‖ ≤ R ↔ box t h R x := by
  simp only [pi_norm_le_iff_of_nonneg hr,box,weigh,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (div_pos (pow_pos ht _) (pow_pos hh _))]
  simp only [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hh _)]

theorem faithful {n : ℕ} {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    Function.Injective (@weigh n t h) := by
  intro x y eq
  funext k j
  have hc : ((t^k.val / h^j.val : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (pow_pos ht _) (pow_pos hh _)).ne'
  exact mul_left_cancel₀ hc (congrFun (congrFun eq k) j)

theorem row_conversion {m : ℕ} {t h c R : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1) (x : J (m+1)) (hx : box (c*t) h R x) :
    box t h (R/c^m) x := by
  intro k j
  have hl := hx k j
  rw [mul_pow,mul_assoc] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc _),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc.le hc' (show k.val ≤ m by omega)) (by positivity)).trans hl

theorem row_shrink {n : ℕ} {t h c R : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1) (x : J n) (hx : box t h R x) :
    box (c*t) h R x := by
  intro k j
  rw [mul_pow,mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le hc')).trans (hx k j)

variable {m : ℕ} {X : Type*}

/-- Conversion from the bounded narrow-column system to ordinary
proper-time derivatives. The predicate A includes any support and norm
restrictions on admissible inputs. -/
theorem sandwich {t h c r R : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hc : 0 < c) (hc' : c ≤ 1) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (F : X → J (m+1)) (A : X → Prop)
    (inner : ∀ x, ‖x‖ ≤ r → ∃ w, A w ∧ weigh (c*t) h (F w) = x)
    (outer : ∀ w, A w → ‖weigh (c*t) h (F w)‖ ≤ R) :
    (∀ x, box t h r x → ∃ w, A w ∧ F w = x) ∧
    (∀ w, A w → box t h (R/c^m) (F w)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,eq⟩ := inner (weigh (c*t) h x)
      ((exactly (mul_pos hc ht) hh hr x).mpr (row_shrink ht hc hc' x hx))
    exact ⟨w,hw,faithful (mul_pos hc ht) hh eq⟩
  · intro w hw
    exact row_conversion ht hc hc' _ ((exactly (mul_pos hc ht) hh hR _).mp (outer w hw))

theorem weakest {F : X → J (m+1)} {p : X → ℝ} {C q h t : ℝ}
    (bound : ∀ w, box t h (C*q*p w) (F w))
    {w : X} (hw : F w 0 4 = 1) :
    1 ≤ C*q*h^4*p w := by
  have e := bound w 0 4
  rw [hw, norm_one] at e
  change t^0*1 ≤ C*q*p w*h^4 at e
  simpa only [pow_zero,one_mul,mul_right_comm (C*q)] using e

theorem initial {h R t : ℝ} {x : J (m+1)} (hx : box t h R x) :
    Disk.box R h (x 0) := by
  intro i
  simpa using hx 0 i

def put (m : ℕ) (v : Five) : J (m+1) := fun k => if k = 0 then v else 0

theorem put_box {t h R : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ R) {v : Five}
    (hv : Disk.box R h v) : box t h R (put m v) := by
  intro k j
  by_cases e : k = 0
  · simpa [e,put] using hv j
  · simp [put,e, mul_nonneg hr (pow_nonneg hh j.val)]

/-- The disk concerns subtraction of scalar invariants. The higher rows
can simultaneously be kept fixed in the inner construction. -/
theorem invariant_response {h t r R : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (F : X → J (m+1)) (A : X → Prop) (b : Five)
    (inner : ∀ x, box t h r x → ∃ w, A w ∧ F w = x)
    (outer : ∀ w, A w → box t h R (F w)) :
    (∀ z : ℂ, ‖z‖ ≤ (r * Disk.weight b h + r^2*h^4)/3 →
     ∃ w, A w ∧ quad (b + F w 0) - quad b = z ∧ ∀ k, k ≠ 0 → F w k = 0) ∧
    (∀ w, A w → ‖quad (b + F w 0) - quad b‖ ≤ 16*(R * Disk.weight b h + R^2*h^4)) := by
  constructor
  · intro z hz
    obtain ⟨v,hv,he⟩ := (Disk.sandwich b hr hh).1 z hz
    obtain ⟨w,hw,eq⟩ := inner (put m v) (put_box hh hr hv)
    exact ⟨w, hw, by simpa [eq,put,quad,Disk.invariant] using he,
      fun k hk => by simp [eq,put,hk]⟩
  · exact fun w hw => (Disk.sandwich b hR hh).2 _ (initial (outer w hw))

theorem unpack {h R : ℝ} {v : Five} (hh : 0 < h) (hr : 0 ≤ R)
    (hv : Disk.box R h v) :
    ∃ b, ‖b‖ ≤ R ∧ dilate h b = v := by
  refine ⟨fun j => v j / (h:ℂ)^j.val,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    rw [norm_div, norm_pow, Complex.norm_real,Real.norm_eq_abs, abs_of_pos hh,
      div_le_iff₀ (pow_pos hh _)]
    exact hv i
  · funext j
    exact mul_div_cancel₀ _ (pow_ne_zero j.val (Complex.ofReal_ne_zero.mpr hh.ne'))

theorem spectrum_response {h t r R : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (F : X → J (m+1)) (A : X → Prop)
    (inner : ∀ x, box t h r x → ∃ w, A w ∧ F w = x)
    (outer : ∀ w, A w → box t h R (F w)) :
    (∀ x y z : ℂ, x+y+z=0 → ‖x‖ ≤ 2*r*h^2 → ‖y‖ ≤ 2*r*h^2 → ‖z‖ ≤ 2*r*h^2 →
      ∃ w, A w ∧ (∀ u : ℂ, (u • (1:Mat) - W (F w 0)).det = (u-x)*(u-y)*(u-z)) ∧
        ∀ k, k ≠ 0 → F w k = 0) ∧
    (∀ w, A w → ∀ z : ℂ, (z • (1:Mat) - W (F w 0)).det = 0 →
      ‖z‖ ≤ h^2*(Roots.radius * R)) := by
  have he : ‖(h:ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  constructor
  · intro x y z h0 hx hy hz
    obtain ⟨b,hb,hs⟩ := Roots.scaled_realize (Complex.ofReal_ne_zero.mpr hh.ne') h0
      (R := r) (by rwa [he]) (by rwa [he]) (by rwa [he])
    have hv : Disk.box r h (dilate h b) := by
      intro i
      rw [dilate,norm_mul,norm_pow,he,mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans hb) (pow_pos hh _).le
    obtain ⟨w,hw,eq⟩ := inner (put m (dilate h b)) (put_box hh.le hr hv)
    exact ⟨w,hw,by simpa [eq,put] using hs,fun k hk => by simp [eq,put,hk]⟩
  · intro w hw z hz
    obtain ⟨b,hb,eq⟩ := unpack hh hR (initial (outer w hw))
    rw [← eq] at hz
    simpa only [he] using Roots.scaled_outer hb hz

#print axioms exactly
#print axioms faithful
#print axioms row_conversion
#print axioms row_shrink
#print axioms sandwich
#print axioms weakest
#print axioms initial
#print axioms put_box
#print axioms invariant_response
#print axioms unpack
#print axioms spectrum_response
end Weyl.Realize
