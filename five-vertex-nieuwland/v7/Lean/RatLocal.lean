import GridCriterion

/-! An executable rational test for a neighborhood defined by nine edges.
The comparison uses no restriction on the size of the integer inputs.
The short distance bound follows separately from each successful edge test. -/
namespace Five.Box7
open Cells Tetra FourVertex Meter
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

def nineBox (w : ℝ) (P : Solid) : Prop :=
  ∃ σ : Equiv.Perm Vertex,
    edge w P σ 1 0 18 ∧ edge w P σ 2 0 18 ∧ edge w P σ 2 1 18 ∧
    (∀ i : Fin 3, edge w P σ 3 i.castSucc.castSucc (6+3*theta^2)) ∧
    (∀ i : Fin 3, edge w P σ 4 i.castSucc.castSucc (6+3*theta^2))

namespace RatLocal

def tau : ℚ := 1.580541467906
def d2 (n : ℕ) (q : Fin 8 → ℤ) (i j : Vertex) : ℚ :=
  let X := data (fun k => (q k : ℚ)/n)
  ∑ l,(X i l-X j l)^2

def near (n : ℕ) (q : Fin 8 → ℤ) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℚ) : Prop :=
  |12*tau^2*d2 n q (σ i) (σ j) - y| < 0.00197

instance (n : ℕ) (q : Fin 8 → ℤ) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℚ) :
    Decidable (near n q σ i j y) := by unfold near;infer_instance

end RatLocal

open RatLocal in
def localQ (n : ℕ) (q : Fin 8 → ℤ) : Prop :=
  ∃ σ : Equiv.Perm Vertex,
    near n q σ 1 0 18 ∧ near n q σ 2 0 18 ∧ near n q σ 2 1 18 ∧
    (∀ i : Fin 3, near n q σ 3 i.castSucc.castSucc (6+3*tau^2)) ∧
    (∀ i : Fin 3, near n q σ 4 i.castSucc.castSucc (6+3*tau^2))

instance (n : ℕ) (q : Fin 8 → ℤ) : Decidable (localQ n q) := by
  unfold localQ
  infer_instance

namespace RatLocal

variable {n : ℕ} {q : Fin 8 → ℤ} {σ : Equiv.Perm Vertex} {i j : Vertex}

private lemma coord (i : Vertex) (l : Fin 3) :
    ((data (fun k => (q k:ℚ)/n) i l : ℚ) : ℝ) = geom (grid n q) i l := by
  fin_cases i <;> fin_cases l <;> simp [data,geom,grid]

lemma d2_eq (n : ℕ) (q : Fin 8 → ℤ) (i j : Vertex) :
    (d2 n q i j : ℝ) = dist (geom (grid n q) i) (geom (grid n q) j)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [d2,Rat.cast_sum,Rat.cast_pow,Rat.cast_sub,Real.dist_eq,sq_abs]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun x : ℝ => x^2) (congrArg₂ (fun a b : ℝ => a-b)
    (coord (n:=n) (q:=q) i k) (coord (n:=n) (q:=q) j k))

lemma convert_iff (y : ℚ) : near n q σ i j y ↔
    |12*(tau:ℝ)^2 * dist (geom (grid n q) (σ i)) (geom (grid n q) (σ j))^2 - (y:ℝ)| < 0.00197 := by
  rw [near,←d2_eq]
  rw [show (0.00197:ℝ) = ((0.00197:ℚ):ℝ) by norm_num]
  constructor <;> intro h <;> exact_mod_cast h

lemma close : 2 ≤ theta^2 ∧ theta^2 ≤ 4 ∧ 2 ≤ (tau:ℝ)^2 ∧ (tau:ℝ)^2 ≤ 4 ∧
    |theta^2-(tau:ℝ)^2| ≤ 0.00000001 := by
  obtain ⟨a,b⟩ := Origin.verified.height
  norm_num [tau,abs_le]
  split_ands <;> nlinarith only [a,b]

lemma bridge {x z d y u w : ℝ} (pos : 0 ≤ d) (lo : 2 ≤ x) (hi : y ≤ 18)
    (a : |x-z| ≤ 0.00000001) (b : |y-u| ≤ 0.0000001) (c : w ≤ 0.002)
    (p : |12*x*d-y| < w) : |12*z*d-u| < w+0.00001 := by
  have l : d ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right lo pos,hi,c,(abs_lt.mp p).2]
  have e : |(x-z)*d| ≤ 0.00000001 := by
    rw [abs_mul,abs_of_nonneg pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) l).trans a
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp b,abs_lt.mp p]

lemma forward {y : ℝ} {u : ℚ} (hi : y ≤ 18) (b : |y-(u:ℝ)| ≤ 0.0000001)
    (h : edge 0.00196 (geom (grid n q)) σ i j y) : near n q σ i j u := by
  apply (convert_iff u).mpr
  rw [show (0.00197:ℝ) = 0.00196 + 0.00001 by norm_num]
  exact bridge (sq_nonneg _) close.1 hi close.2.2.2.2 b (by norm_num) h

lemma backward {y : ℝ} {u : ℚ} (hi : (u:ℝ) ≤ 18) (b : |(u:ℝ)-y| ≤ 0.0000001)
    (h : near n q σ i j u) : edge 0.00198 (geom (grid n q)) σ i j y := by
  rw [convert_iff] at h
  unfold edge
  rw [show (0.00198:ℝ) = 0.00197 + 0.00001 by norm_num]
  have e := close.2.2.2.2
  rw [abs_sub_comm] at e
  exact bridge (sq_nonneg _) close.2.2.1 hi e b (by norm_num) h

lemma side : |6+3*theta^2 - ((6+3*tau^2:ℚ):ℝ)| ≤ 0.0000001 := by
  push_cast
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp close.2.2.2.2]
end RatLocal

open RatLocal

theorem localQ_of {n : ℕ} {q : Fin 8 → ℤ} (h : localBox 0.00196 (geom (grid n q))) :
    localQ n q := by
  obtain ⟨σ,a,b,c,d,e,_⟩ := h
  have top : 6+3*theta^2 ≤ 18 := by linarith only [RatLocal.close.2.1]
  have base (i j : Vertex) (h : edge 0.00196 (geom (grid n q)) σ i j 18) :
      RatLocal.near n q σ i j 18 := forward le_rfl (by norm_num) h
  exact ⟨σ,base _ _ a,base _ _ b,base _ _ c,fun i => forward top side (d i),
    fun i => forward top side (e i)⟩

theorem localQ_to {n : ℕ} {q : Fin 8 → ℤ} (h : localQ n q) :
    nineBox 0.00198 (geom (grid n q)) := by
  obtain ⟨σ,a,b,c,d,e⟩ := h
  have top : ((6+3*tau^2:ℚ):ℝ) ≤ 18 := by norm_num [tau]
  have bound := side
  rw [abs_sub_comm] at bound
  have base (i j : Vertex) (h : RatLocal.near n q σ i j 18) :
      edge 0.00198 (geom (grid n q)) σ i j 18 := backward (by norm_num) (by norm_num) h
  exact ⟨σ,base _ _ a,base _ _ b,base _ _ c,fun i => backward top bound (d i),
    fun i => backward top bound (e i)⟩
#print axioms localQ_of
#print axioms localQ_to
end Five.Box7
