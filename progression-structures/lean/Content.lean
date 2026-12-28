import Mathlib.Tactic

namespace Content

abbrev Vec := ℤ × ℤ
abbrev Mat := Vec × Vec

def dt (x y : Vec) : ℤ := x.1*y.2 - x.2*y.1
def dot (x y : Vec) : ℤ := x.1*y.1 + x.2*y.2
def app (P : Mat) (x : Vec) : Vec := (dot P.1 x, dot P.2 x)
def run : List Mat → Vec → Vec
  | [], x => x
  | P :: Ps, x => run Ps (app P x)
def product : List Mat → ℤ
  | [] => 1
  | P :: Ps => product Ps * dt P.1 P.2

theorem det_run (Ps : List Mat) (s u : Vec) :
    dt (run Ps s) (run Ps u) = product Ps * dt s u := by
  induction Ps generalizing s u with
  | nil => simp [run, product]
  | cons P Ps ih =>
    rw [run, run, product, ih]
    unfold app dt dot
    ring

/-- The input w is a Bézout witness for the primitive count row v.
    No bound on any entry, nor on the length of the gap, is required. -/
theorem gap_identity (Ps : List Mat) (v w s u : Vec) (c t : ℤ)
    (hw : dot v w = 1)
    (hz : dot v (run Ps s) = 0)
    (ht : c * dot v (run Ps u) = t) :
    c * product Ps * dt s u = t * dt (run Ps s) w := by
  have helper (x y : Vec) :
      dot v w * dt x y = dot v y * dt x w + dot v x * dt w y := by
    unfold dot dt
    ring
  have h := helper (run Ps s) (run Ps u)
  rw [hw,hz,one_mul,zero_mul,add_zero,det_run] at h
  rw [mul_assoc, h, ← mul_assoc, ht]

theorem gap_divides (Ps : List Mat) (v w s u : Vec) (c t : ℤ)
    (hw : dot v w = 1)
    (hz : dot v (run Ps s) = 0)
    (ht : c * dot v (run Ps u) = t) :
    t ∣ c * product Ps * dt s u :=
  ⟨_,gap_identity Ps v w s u c t hw hz ht⟩

/-- Accumulate large-prime budgets in multiplicative form.
    The two factors encode the two sets of costs paid at each level. -/
theorem accumulate (g c h : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ i, 0 ≤ h i)
    (ht : ∀ i < n, g (i+1) ≤ g i * c i * h i) :
    g n ≤ g 0 * (∏ i ∈ Finset.range n, c i) * (∏ i ∈ Finset.range n, h i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => ht i (by omega))
    have step := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hc n)) (hh n)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (ht n (by omega)).trans (step.trans_eq (by ring))

#print axioms det_run
#print axioms gap_identity
#print axioms gap_divides
#print axioms accumulate
end Content
