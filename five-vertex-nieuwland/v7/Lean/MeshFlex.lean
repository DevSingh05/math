import GlobalFive

/-! Stable mesh certificate near the exceptional pair of projections.
The inter-pole distance of the unnormalized bipyramid is sqrt(12) * theta.
Only squared distances are used by the test. -/
noncomputable section
namespace Five.Flex
open Tetra FourVertex Real
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def localEdge (Q : Solid) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℝ) : Prop :=
  |12*theta^2 * dist (Q (σ i)) (Q (σ j))^2 - y| ≤ 0.000134

def localTest (Q : Solid) : Prop :=
  ∃ σ : Equiv.Perm Vertex,
    localEdge Q σ 1 0 18 ∧ localEdge Q σ 2 0 18 ∧ localEdge Q σ 2 1 18 ∧
    (∀ i : Fin 3, localEdge Q σ 3 i.castSucc.castSucc (6+3*theta^2)) ∧
    (∀ i : Fin 3, localEdge Q σ 4 i.castSucc.castSucc (6+3*theta^2)) ∧
    localEdge Q σ 3 4 (12*theta^2)

def edge (t : ℝ) (Q : Solid) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℝ) : Prop :=
  |t*(12*theta^2 * dist (Q (σ i)) (Q (σ j))^2) - y| ≤ 0.000134

def test (Q : Solid) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ σ : Equiv.Perm Vertex,
    edge t Q σ 1 0 18 ∧ edge t Q σ 2 0 18 ∧ edge t Q σ 2 1 18 ∧
    (∀ i : Fin 3, edge t Q σ 3 i.castSucc.castSucc (6+3*theta^2)) ∧
    (∀ i : Fin 3, edge t Q σ 4 i.castSucc.castSucc (6+3*theta^2)) ∧
    edge t Q σ 3 4 (12*theta^2)

private def dilation := √12 * theta
private def placed (Q : Solid) (σ : Equiv.Perm Vertex) : Solid :=
  fun i => dilation • Q (σ i)

private lemma dilation_bounds : 0 < dilation ∧ dilation ≤ 6 ∧ theta^2 ≤ 2.5 := by
  obtain ⟨t,u⟩ := Origin.verified.height
  have h : theta^2 ≤ 2.5 := by nlinarith only [t,u]
  have p : 0 < theta := by linarith only [t]
  refine ⟨mul_pos (by positivity) p,?_,h⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [dilation,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  linarith only [h]

private lemma local_control {s t y : ℝ} (ps : 0 ≤ s) (pt : 0 ≤ t) (b : y ≤ 30)
    (h : |s^2-y| ≤ 0.000134) (gap : |s-t| ≤ 0.0000012) :
    WeightMetric.Near (t^2) y := by
  have k : s ≤ 6 := by nlinarith only [b,abs_le.mp h]
  have l : t ≤ 7 := by linarith only [k,abs_le.mp gap]
  have r : |s^2-t^2| ≤ 13 * 0.0000012 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ps pt)]
    exact mul_le_mul (by linarith only [k,l]) gap (abs_nonneg _) (by norm_num)
  unfold WeightMetric.Near
  rw [abs_le] at r h ⊢
  constructor <;> linarith only [h,r]

private lemma transport {P Q : Solid} (d : dist Q P < 0.0000001)
    {σ : Equiv.Perm Vertex} {i j : Vertex} {y : ℝ} (u : y ≤ 30) (h : localEdge Q σ i j y) :
    WeightMetric.Near (dist (placed P σ i) (placed P σ j)^2) y := by
  have t (k : Vertex) : dist (placed Q σ k) (placed P σ k) ≤ 0.0000006 := by
    rw [placed,placed,dist_smul₀,Real.norm_eq_abs,abs_of_pos dilation_bounds.1]
    have g := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 0.0000001)).mp d (σ k)
    have l := mul_le_mul dilation_bounds.2.1 g.le dist_nonneg (by norm_num)
    exact l.trans (by norm_num)
  apply local_control (s:=dist (placed Q σ i) (placed Q σ j)) dist_nonneg dist_nonneg u
  · rw [placed,placed,dist_smul₀,Real.norm_eq_abs,abs_of_pos dilation_bounds.1,
      mul_pow,dilation,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    exact h
  · have a := dist_triangle (placed Q σ i) (placed P σ i) (placed Q σ j)
    have b := dist_triangle (placed P σ i) (placed P σ j) (placed Q σ j)
    have c := dist_triangle (placed P σ i) (placed Q σ i) (placed P σ j)
    have g := dist_triangle (placed Q σ i) (placed Q σ j) (placed P σ j)
    rw [dist_comm (placed P σ j) (placed Q σ j)] at b
    rw [dist_comm (placed P σ i) (placed Q σ i)] at c
    rw [abs_le]
    constructor <;> linarith only [a,b,c,g,t i,t j]

theorem local_sound {P Q : Solid} (d : dist Q P < 0.0000001)
    (h : localTest Q) : Origin.scale ≤ number (hull P) := by
  obtain ⟨σ,a,b,c,u,v,w⟩ := h
  have mid : 6+3*theta^2 ≤ 30 := by linarith only [dilation_bounds.2.2]
  have endpts : 12*theta^2 ≤ 30 := by linarith only [dilation_bounds.2.2]
  have ng : WeightMetric.NearShape (placed P σ) theta :=
    ⟨transport d (by norm_num) a,transport d (by norm_num) b,transport d (by norm_num) c,
      fun i => transport d mid (u i),fun i => transport d mid (v i),transport d endpts w⟩
  have eq : number (hull (placed P σ)) = number (hull (P ∘ σ)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) dilation_bounds.1.ne' (P ∘ σ)
  rw [Meter.reindex P σ] at eq
  exact (Passage5.distance_expanded _ ng).1.trans_eq eq

theorem sound {P Q : Solid} (d : dist Q P < 0.0000001)
    (h : test Q) : Origin.scale ≤ number (hull P) := by
  obtain ⟨t,p,u,σ,a,b,c,j,k,w⟩ := h
  let widen (S : Solid) : Solid := fun i => √t • S i
  have dn : dist (widen Q) (widen P) < 0.0000001 := by
    apply (dist_pi_lt_iff (by norm_num : (0:ℝ) < 0.0000001)).mpr
    intro i
    dsimp only [widen]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr p)]
    have su : √t ≤ 1 := Real.sqrt_le_iff.mpr (by constructor <;> first | norm_num; done | simpa using u)
    exact (mul_le_of_le_one_left dist_nonneg su).trans_lt ((dist_le_pi_dist Q P i).trans_lt d)
  have e {i j : Vertex} {y : ℝ} (r : edge t Q σ i j y) : localEdge (widen Q) σ i j y := by
    unfold localEdge
    dsimp only [widen]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr p),
      mul_pow,Real.sq_sqrt p.le,mul_left_comm]
    exact r
  have z : localTest (widen Q) := ⟨σ,e a,e b,e c,fun i => e (j i),fun i => e (k i),e w⟩
  have eq : number (hull (widen P)) = number (hull P) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) (Real.sqrt_pos.mpr p).ne' P
  exact (local_sound dn z).trans_eq eq

#print axioms sound
end Five.Flex
