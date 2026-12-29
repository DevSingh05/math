import Mathlib.Tactic

/-! Finite parts of the connected-correlation test. -/
namespace ConnectedTest
open Finset Real

theorem triangular {m D u : ℝ} (hm : 1 ≤ m) (hD : 2*m ≤ D)
    (hu : m - m*(m-1)/(D-1) ≤ u) : m/2 ≤ u := by
  have hp : 0 < D-1 := by linarith
  have h : m*(m-1)/(D-1) ≤ m/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  linarith

theorem many {p B : ℝ} (hp : 0 ≤ p)
    (h : 2/5 ≤ (1-p)*(1/4)+p*B^2) : 3/20 ≤ p*B^2 := by
  linarith

theorem two_parts {r s u v t : ℝ} (h : (r+s)/4 ≤ t) (ht : t ≤ 2*(u+v)) :
    (r+s)/16 ≤ u ∨ (r+s)/16 ≤ v := by
  by_contra! hbad
  linarith

theorem clip {b m D H C t u : ℝ} (hm : 0 < m) (hD : 0 < D)
    (hH : 512*C^2*D^2 ≤ H) (hp : 0 < H)
    (hb : b^2 ≤ 4*C^2*D/m) (hu : 1/16 ≤ u)
    (ht : u ≤ t + b^2*(m*D/H)) : 1/32 ≤ t := by
  have hx : b^2*(m*D/H) ≤ 1/128 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    have hh := (le_div_iff₀ hm).mp hb
    linarith only [mul_le_mul_of_nonneg_right hh hD.le,hH]
  linarith

theorem high_cycles {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (h : ∀ i ∈ s, 2 ≤ n i) :
    ∑ i ∈ s, (if 3 ≤ n i then n i else 0) ≤
      3 * ∑ i ∈ s, (n i - 2) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := h i hi
  split_ifs <;> omega

theorem forest {b e edges : ℕ} (h : b ≤ 2*edges+3*e) :
    (b:ℝ)/16 + (e:ℝ)/4 ≤ (edges:ℝ)/8 + (e:ℝ)/2 := by
  have h' : (b:ℝ) ≤ 2*edges+3*e := by exact_mod_cast h
  linarith

theorem leaf {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hone : ∑ i ∈ s, p i = 1)
    {v : ℝ} (hv : ∑ i ∈ s, p i*f i^2 ≤ v^2) (hn : 0 ≤ v) :
    ∑ i ∈ s, p i*|f i| ≤ v := by
  have h := sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*|f i|)
  have h₁ : ∑ i ∈ s, Real.sqrt (p i)*(Real.sqrt (p i)*|f i|) =
      ∑ i ∈ s, p i*|f i| := by
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,← sq,Real.sq_sqrt (hp i hi)]
  have h₂ : ∑ i ∈ s, Real.sqrt (p i)^2 = 1 :=
    (sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi)).trans hone
  have h₃ : ∑ i ∈ s, (Real.sqrt (p i)*|f i|)^2 =
       ∑ i ∈ s, p i*f i^2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hp i hi),sq_abs]
  rw [h₁,h₂,h₃,one_mul] at h
  nlinarith

theorem factorial (k c : ℕ) (h : c ≤ k) :
    c.factorial ≤ k^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul h (ih (by omega))

theorem diagonal {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑ c ∈ range (k+1), x^c / c.factorial ≤
      (∑ c ∈ range (k+1), (Real.sqrt (k*x))^c / c.factorial)^2 := by
  let f (c : ℕ) := (Real.sqrt (k*x))^c / c.factorial
  rw [sq,sum_mul]
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  apply le_trans _ (single_le_sum (f := fun i => f c * f i)
     (fun i _ => by unfold f; positivity) hc)
  dsimp [f]
  rw [← sq, div_pow,← pow_mul, mul_comm c 2, pow_mul,
      Real.sq_sqrt (by positivity), mul_pow]
  have hh : (c.factorial:ℝ) ≤ (k:ℝ)^c := by
    exact_mod_cast factorial k c (Nat.le_of_lt_succ (mem_range.mp hc))
  field_simp
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hh (show 0 ≤ x^c by positivity)

theorem negative {w u v : ℝ} (hw : 1/2 ≤ w) (hu : |u+w| ≤ 1/8)
    (hv : |u-v| ≤ 1/8) : v ≤ -1/4 := by
  have := abs_le.mp hu
  have := abs_le.mp hv
  linarith

theorem kernel {L n W s t : ℝ} (hW : 0 ≤ W) (hn : n ≤ 6*W)
    (hL : 160*W ≤ L) (hs : L/2 - 3*n/2 ≤ s) (ht : s - 16*W ≤ t) :
    L/4 ≤ t := by linarith

end ConnectedTest
#print axioms ConnectedTest.triangular
#print axioms ConnectedTest.many
#print axioms ConnectedTest.two_parts
#print axioms ConnectedTest.clip
#print axioms ConnectedTest.high_cycles
#print axioms ConnectedTest.forest
#print axioms ConnectedTest.leaf
#print axioms ConnectedTest.factorial
#print axioms ConnectedTest.diagonal
#print axioms ConnectedTest.negative
#print axioms ConnectedTest.kernel
