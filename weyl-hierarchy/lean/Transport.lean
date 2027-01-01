import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Vacuum Bianchi algebra and the connection action

The slots 0,1,2 correspond to spatial frame vectors 1,2,3. Contract
bilinearly with m=(1,i,0) and its conjugate. All components are scaled
by a common factor four. Covariant derivatives are taken before projection.
-/
noncomputable section
open Complex

namespace Weyl.Transport

abbrev Slot := Fin 3
abbrev Mat := Slot → Slot → ℂ
abbrev Five := Fin 5 → ℂ

def plus (W : Mat) (j : Slot) := W 0 j + I * W 1 j
def minus (W : Mat) (j : Slot) := W 0 j - I * W 1 j

def components (W : Mat) : Five :=
  ![minus W 0 - I * minus W 1, -(W 2 0 - I * W 2 1), W 2 2, plus W 2,
      plus W 0 + I * plus W 1]

/-- W is the electric part plus i times the magnetic part. The matrices
A,B,C,T are its covariant derivatives along the three spatial frame vectors
and the time vector. Each column obeys the vacuum divergence and curl laws. -/
structure Bianchi (T A B C : Mat) : Prop where
  div : ∀ j, A 0 j + B 1 j + C 2 j = 0
  first : ∀ j, T 0 j = -I * (B 2 j - C 1 j)
  second : ∀ j, T 1 j = -I * (C 0 j - A 2 j)
  third : ∀ j, T 2 j = -I * (A 1 j - B 0 j)

theorem projected {T A B C : Mat} (h : Bianchi T A B C) (j : Slot) :
    plus (T - C) j = -(A + I • B) 2 j ∧ (T - C) 2 j = minus (A + I • B) j := by
  have hc : C 2 j = -(A 0 j + B 1 j) := eq_neg_of_add_eq_zero_right (h.div j)
  constructor <;> simp only [plus, minus, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h.first, h.second, h.third, hc] <;>
    apply Complex.ext <;> simp <;> ring

theorem transport {T A B C : Mat} (h : Bianchi T A B C)
    (sym : ∀ i j, (A + I • B) i j = (A + I • B) j i) (j : Fin 4) :
    components (T - C) j.succ = -components (A + I • B) j.castSucc := by
  have hp (l : Slot) := (projected h l).1
  have hm (l : Slot) := (projected h l).2
  fin_cases j
  · change -((T-C) 2 0 - I * (T-C) 2 1) = _
    rw [hm, hm]
    rfl
  · change (T-C) 2 2 = -(-((A + I • B) 2 0 - I * (A + I • B) 2 1))
    rw [hm, minus, sym 0 2, sym 1 2, neg_neg]
  · exact hp 2
  · change plus (T-C) 0 + I * plus (T-C) 1 = -(plus (A + I • B) 2)
    rw [hp, hp, plus, sym 0 2, sym 1 2]
    ring

#print axioms projected
#print axioms transport

def skew (a b c : ℂ) : Mat :=
  ![![0,a,b], ![-a,0,c], ![-b,-c,0]]

def act (K W : Mat) : Mat :=
  fun i j => ∑ k, (K i k * W k j + W i k * K j k)

def band (p q r : ℂ) (w : Five) : Five :=
  ![2*p*w 0 + 2*r*w 1,
    p*w 1 - (q/2)*w 0 + (3*r/2)*w 2,
    -q*w 1 + r*w 3,
    -p*w 3 - (3*q/2)*w 2 + (r/2)*w 4,
    -2*p*w 4 - 2*q*w 3]

theorem skew_form {K : Mat} (h : ∀ i j, K i j = -K j i) :
    K = skew (K 0 1) (K 0 2) (K 1 2) := by
  have hz (i : Slot) : K i i = 0 := by
    have hh := h i i
    exact (mul_eq_zero.mp (show (2:ℂ) * K i i = 0 by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hh)).resolve_left two_ne_zero
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact h _ _

theorem mixing {W : Mat} (sym : ∀ i j, W i j = W j i)
    (trace : W 0 0 + W 1 1 + W 2 2 = 0) (a b c : ℂ) :
    components (act (skew a b c) W) =
      band (I*a) (-b-I*c) (-b+I*c) (components W) := by
  have ht : W 2 2 = -(W 0 0 + W 1 1) := eq_neg_of_add_eq_zero_right trace
  funext i
  fin_cases i <;>
    simp [components, plus, minus, band, act, skew, Fin.sum_univ_three,
      sym 1 0, sym 2 0, sym 2 1, ht] <;>
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring

theorem connection {W K : Mat} (sym : ∀ i j, W i j = W j i)
    (trace : W 0 0 + W 1 1 + W 2 2 = 0) (h : ∀ i j, K i j = -K j i) :
    ∃ p q r, components (act K W) = band p q r (components W) := by
  rw [skew_form h]
  exact ⟨_,_,_,mixing sym trace _ _ _⟩

#print axioms skew_form
#print axioms mixing
#print axioms connection
end Weyl.Transport

namespace Weyl.Transport

/-- A derivative of the Weyl tensor, represented by its electric and
magnetic slots before differentiating the frame. -/
structure Parts where
  E : Mat
  B : Mat

def Parts.W (d : Parts) : Mat := d.E + I • d.B

/-- Rows of the two-form C_{αβ0j}, in time-first order. -/
def Parts.column (d : Parts) (j : Slot) : Fin 4 → Fin 4 → ℂ :=
  ![![0,d.E 0 j,d.E 1 j,d.E 2 j],
    ![-d.E 0 j,0,-d.B 2 j,d.B 1 j],
    ![-d.E 1 j,d.B 2 j,0,-d.B 0 j],
    ![-d.E 2 j,-d.B 1 j,d.B 0 j,0]]

/-- The contracted and cyclic Bianchi identities give the sign of the
complex curl. For a vacuum curvature derivative the 0j slots suffice. -/
theorem divcurl (D : Fin 4 → Parts)
    (hc : ∀ a j, -(D 0).column j 0 a + (D 1).column j 1 a +
      (D 2).column j 2 a + (D 3).column j 3 a = 0)
    (hd : ∀ a b c j, (D a).column j b c + (D b).column j c a +
      (D c).column j a b = 0) :
    Bianchi (D 0).W (D 1).W (D 2).W (D 3).W := by
  constructor
  · intro j
    have h := hc 0 j
    have h' := hd 1 2 3 j
    simp [Parts.column] at h h'
    simp [Parts.W]
    linear_combination -h - I * h'
  · intro j
    have h := hc 1 j
    have h' := hd 0 2 3 j
    simp [Parts.column] at h h'
    simp [Parts.W]
    linear_combination -h - I * h' + ((D 2).B 2 j - (D 3).B 1 j) * Complex.I_sq
  · intro j
    have h := hc 2 j
    have h' := hd 0 3 1 j
    simp [Parts.column] at h h'
    simp [Parts.W]
    linear_combination -h - I * h' + ((D 3).B 0 j - (D 1).B 2 j) * Complex.I_sq
  · intro j
    have h := hc 3 j
    have h' := hd 0 1 2 j
    simp [Parts.column] at h h'
    simp [Parts.W]
    linear_combination -h - I * h' + ((D 1).B 1 j - (D 2).B 0 j) * Complex.I_sq

#print axioms divcurl

end Weyl.Transport

namespace Weyl.Transport

/-- The spatial two-form with entries -ε_{ijℓ} b_ℓ. -/
def cross (b : Slot → ℂ) : Mat := skew (-b 2) (b 1) (-b 0)

/-- In the time slots of E the frame variation replaces e₀ by v. -/
def boostE (v : Slot → ℂ) (B : Mat) : Mat :=
  fun i j => ∑ k, v k * (cross (fun l => B l j) k i + cross (fun l => B l i) k j)

/-- For the i-th row of B take the oriented complement (i+1,i+2).
The first two terms replace a spatial vector by its boost contribution.
The last uses the spatial-spatial Weyl components. -/
def boostB (v : Slot → ℂ) (E : Mat) : Mat :=
  fun i j => -(v (i+1) * E (i+2) j - v (i+2) * E (i+1) j +
    ∑ k, v k * cross (E i) k j)

theorem cross_action (v u : Slot → ℂ) (i : Slot) :
    (∑ k, v k * cross u k i) = ∑ k, cross v i k * u k := by
  fin_cases i <;> simp [cross,skew,Fin.sum_univ_three] <;> ring

theorem boost_E (v : Slot → ℂ) {B : Mat} (sym : ∀ i j, B i j = B j i) :
    boostE v B = act (cross v) B := by
  funext i j
  simp only [boostE, mul_add, Finset.sum_add_distrib, cross_action, act]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [sym k i, mul_comm]

theorem boost_B (v : Slot → ℂ) (E : Mat) :
    boostB v E = -act (cross v) E := by
  funext i j
  simp only [boostB, cross_action, act, Pi.neg_apply, Finset.sum_add_distrib]
  congr 2
  · fin_cases i <;> simp [cross,skew,Fin.sum_univ_three] <;> ring
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- R is the transpose of the spatial connection matrix. -/
theorem frame (R : Mat) (v : Slot → ℂ) (d : Parts)
    (sym : ∀ i j, d.B i j = d.B j i) :
    (act R d.E + boostE v d.B) + I • (act R d.B + boostB v d.E) =
      act (R - I • cross v) d.W := by
  rw [boost_E v sym,boost_B]
  funext i j
  simp only [Parts.W,act, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Complex.ext <;> simp <;> ring

#print axioms cross_action
#print axioms boost_E
#print axioms boost_B
#print axioms frame
end Weyl.Transport

namespace Weyl.Transport

theorem band_local (p q r : ℂ) (x y : Five) (j : Fin 5)
    (h : ∀ i : Fin 5, j.val ≤ i.val + 1 → i.val ≤ j.val + 1 → x i = y i) :
    band p q r x j = band p q r y j := by
  fin_cases j
  · simp [band,h 0 (by decide) (by decide),h 1 (by decide) (by decide)]
  · simp [band,h 0 (by decide) (by decide),h 1 (by decide) (by decide),
      h 2 (by decide) (by decide)]
  · simp [band,h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)]
  · simp [band,h 2 (by decide) (by decide),h 3 (by decide) (by decide),
      h 4 (by decide) (by decide)]
  · simp [band,h 3 (by decide) (by decide),h 4 (by decide) (by decide)]

/-- The two connection actions entering equation j+1 can only see
components with index at least j-1. -/
theorem accessible (x y : Five) (j : Fin 4) {K H : Five → Five}
    (hk : ∃ p q r, K = band p q r) (hh : ∃ p q r, H = band p q r)
    (h : ∀ i : Fin 5, j.val ≤ i.val + 1 → x i = y i) :
    K x j.succ + H x j.castSucc = K y j.succ + H y j.castSucc := by
  obtain ⟨_,_,_,rfl⟩ := hk
  obtain ⟨_,_,_,rfl⟩ := hh
  exact congrArg₂ (· + ·)
    (band_local _ _ _ _ _ _ (fun i hi _ => h i (by simp at hi; omega)))
    (band_local _ _ _ _ _ _ (fun i hi _ => h i hi))

theorem components_add (V W : Mat) : components (V + W) = components V + components W := by
  funext j
  fin_cases j <;> simp [components, plus, minus] <;> ring

/-- DN and Dm are the ordinary derivatives of the matrix components,
including differentiation of the frame slots. -/
theorem in_frame {T A B C : Mat} (h : Bianchi T A B C)
    (sym : ∀ i j, (A + I • B) i j = (A + I • B) j i)
    {W K H : Mat} (hs : ∀ i j, W i j = W j i)
    (ht : W 0 0 + W 1 1 + W 2 2 = 0)
    (hk : ∀ i j, K i j = -K j i) (hh : ∀ i j, H i j = -H j i) :
    let DN := T - C + act K W
    let Dm := A + I • B + act H W
    ∃ p q r s u v, ∀ j : Fin 4,
      components DN j.succ = -components Dm j.castSucc +
        band p q r (components W) j.succ + band s u v (components W) j.castSucc := by
  obtain ⟨p,q,r,hK⟩ := connection hs ht hk
  obtain ⟨s,u,v,hH⟩ := connection hs ht hh
  refine ⟨p,q,r,s,u,v,fun j => ?_⟩
  rw [components_add, components_add, hK, hH, Pi.add_apply, Pi.add_apply, transport h sym]
  ring

/-- In the cap estimate k groups of differentiations cost at least
2k-s units when s groups are single tangential hits. After d derivatives
on data, the surviving exponent in doubled units is at least
2(a-1-b)-q. -/
theorem cap_budget (a b q l k s d : ℕ)
    (h : 2*k ≤ 2*b+q+s) (hd : d ≤ l+k) (hk : k ≤ b+q) (ha : b+q+2 ≤ a) :
    d < a-1+l ∧ 2*(a-1-b)-q ≤ 2*(a-1+l-d)+(s-(l+k-d)) := by
  omega

#print axioms band_local
#print axioms accessible
#print axioms components_add
#print axioms in_frame
#print axioms cap_budget
end Weyl.Transport
