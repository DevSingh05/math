import Mathlib.Tactic

/-! Finite inequalities for the prediction bounds on other steps.
The source spectral measure and the conditional projections are inputs. -/
namespace StepPrediction
open Finset

theorem det_window {x d e Q a b M A : ℝ}
    (hd : 0 < d) (he : 0 ≤ e) (hq : 0 ≤ Q)
    (h1 : |d*x-a| ≤ M/d) (h2 : |Q*e*x-b| ≤ Q*A/d) :
    |Q*e*a-d*b| ≤ Q*(A+e*M/d) := by
  calc
    _ = |d*(Q*e*x-b)-Q*e*(d*x-a)| := by congr 1; ring
    _ ≤ |d*(Q*e*x-b)| + |Q*e*(d*x-a)| := abs_sub _ _
    _ ≤ d*(Q*A/d)+Q*e*(M/d) := by
      rw [abs_mul, abs_of_pos hd, abs_mul, abs_of_nonneg (mul_nonneg hq he)]
      gcongr
    _ = _ := by field_simp

theorem zero_remainder {d e Q a b : ℕ} (h : Q*e*a=d*b) :
    d ∣ (Q*e)*a := ⟨b,h⟩

theorem nonzero_remainder {d e Q a b : ℕ} (hn : Q*e*a ≠ d*b) :
    (Nat.gcd d (Q*e):ℤ) ≤ |(Q:ℤ)*e*a-d*b| := by
  have ha : (Nat.gcd d (Q*e):ℤ) ∣ (Q:ℤ)*e*a := by
    exact_mod_cast (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d (Q*e)) a)
  have hb : (Nat.gcd d (Q*e):ℤ) ∣ (d:ℤ)*b := by
    exact_mod_cast (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d (Q*e)) b)
  have hne : (Q:ℤ)*e*a ≠ d*b := by exact_mod_cast hn
  exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
    (by rcases abs_choice ((Q:ℤ)*e*a-d*b) with h|h <;> rw [h]
        · exact dvd_sub ha hb
        · exact dvd_neg.mpr (dvd_sub ha hb))

theorem gcd_lift (d e Q : ℕ) : Nat.gcd d (Q*e) ∣ Q * Nat.gcd d e := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left d (Q*e)) Q)
    (Nat.gcd_dvd_right d (Q*e))

theorem near_resonance {z u v A M Q J D a b : ℝ}
    (hq : 0 ≤ Q) (hb : 0 ≤ b) (hd : 0 < D)
    (h1 : a ≤ J) (h2 : b ≤ J) (hu : 0 ≤ u)
    (hm : 0 ≤ M) (hz : z ≤ Q*a*u+Q*b*v) (hv : v ≤ M/D)
    (h : Q*J*(A+M)/D < z) (hpos : 0 < Q*J) : A/D < u := by
  have h3 : z ≤ Q*J*u+Q*J*(M/D) := by
    apply hz.trans
    exact add_le_add (by gcongr)
      ((mul_le_mul_of_nonneg_left hv (mul_nonneg hq hb)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)))
  apply lt_of_mul_lt_mul_left _ (le_of_lt hpos)
  linarith only [h3,h,show Q*J*(A+M)/D = Q*J*(A/D)+Q*J*(M/D) by ring]

theorem budget {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {K D B : ℝ} (hw : ∑ i ∈ s, w i ^ 2 ≤ K^2*D)
    (hv : ∑ i ∈ s, v i ^ 2 ≤ B) :
    (∑ i ∈ s, w i*v i)^2 ≤ K^2*D*B := by
  apply (sum_mul_sq_le_sq_mul_sq s w v).trans
  exact mul_le_mul hw hv (by positivity)
    ((show 0 ≤ ∑ i ∈ s, w i ^ 2 by positivity).trans hw)

theorem clip_cost {a b : ℝ} (hb : 1 ≤ b) (h : b ≤ a) :
    (1+a)*b ≤ 2*a^2 := by nlinarith

theorem residual {R Z c D : ℝ} (hz : c*D^2 ≤ Z) (hz' : 0 < Z)
    (h : (Z/2)^2 ≤ R*Z) : c*D^2/4 ≤ R := by
  have : Z/4 ≤ R := by
    apply le_of_mul_le_mul_right _ hz'
    linarith
  linarith

#print axioms det_window
#print axioms zero_remainder
#print axioms nonzero_remainder
#print axioms gcd_lift
#print axioms near_resonance
#print axioms budget
#print axioms clip_cost
#print axioms residual
/-- For a fixed residue after multiplication, use the quotient bucket
to recover the numerator. -/
theorem residue_count {d : ℕ} (hd : 0 < d) (p : ℕ)
    (s : Finset ℕ) (h : ∀ a ∈ s, a < d)
    (he : ∀ a ∈ s, ∀ b ∈ s, a*p ≡ b*p [MOD d]) :
    s.card ≤ Nat.gcd d p := by
  let g := Nat.gcd d p
  let k := d/g
  have hg : g ∣ d := Nat.gcd_dvd_left _ _
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hd hg) (Nat.pos_of_dvd_of_pos hg hd)
  refine le_trans (b := (range g).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun a => a/k) (fun a ha => ?_) ?_
  · apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hk,show g*k=d from Nat.mul_div_cancel' hg]
    exact h a ha
  · intro a ha b hb hab
    have r : a%k = b%k := Nat.ModEq.cancel_right_div_gcd hd (he a ha b hb)
    calc
      a = a%k+k*(a/k) := (Nat.mod_add_div a k).symm
      _ = b%k+k*(b/k) := by rw [r,show a/k=b/k from hab]
      _ = b := Nat.mod_add_div b k

/-- The two signs of nonzero small determinants, with zero represented
by the exceptional reduced-denominator calculation instead. -/
theorem small_determinants {d : ℕ} (hd : 0 < d) (p W : ℕ)
    (s : Finset ℕ) (h : ∀ a ∈ s, a < d)
    (tag : ℕ → ℕ) (lim : ∀ a ∈ s, tag a < 2*(W/Nat.gcd d p))
    (he : ∀ a ∈ s, ∀ b ∈ s, tag a = tag b → a*p ≡ b*p [MOD d]) :
    s.card ≤ 2*W := by
  let g := Nat.gcd d p
  let n := 2*(W/g)
  let S := fun i => s.filter (fun a => tag a = i)
  have sub : s ⊆ (range n).biUnion S := by
    intro a ha
    exact mem_biUnion.mpr ⟨tag a,mem_range.mpr (lim a ha),mem_filter.mpr ⟨ha,rfl⟩⟩
  have hs (i : ℕ) : (S i).card ≤ g := by
    refine residue_count hd p _ (fun a ha => h a (mem_filter.mp ha).1) ?_
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact he _ ha _ hb (ha'.trans hb'.symm)
  calc
    s.card ≤ ∑ i ∈ range n, (S i).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range n, g := sum_le_sum (fun i _ => hs i)
    _ = n*g := by simp
    _ ≤ 2*W := by
      unfold n
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem entropy_cell {H j p t : ℝ} (hj : 2 ≤ t*j)
    (left : (1+2*t)*j ≤ H)
    (right : H ≤ 1+(1-p)*((1+t)*j)+p*(2*j)) :
    t*j/2 ≤ p*(1-t)*j := by
  linarith

#print axioms residue_count
#print axioms small_determinants
#print axioms entropy_cell

end StepPrediction
