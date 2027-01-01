import Passage12
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Four active linear constraints suffice to preserve or increase
a planar scale. Ties and redundant inequalities are allowed. -/
noncomputable section
namespace Five.Vertex13
open Module Matrix
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

abbrev D := Fin 4
abbrev Vec := D → ℝ
abbrev Line := Vec →ₗ[ℝ] ℝ
def sqr (z : Vec) := z 0 ^ 2 + z 1 ^ 2
def slope (z v : Vec) := z 0*v 0+z 1*v 1

variable {ι : Type} [Fintype ι] (A : ι → Line) (b : ι → ℝ)
def room (z : Vec) := ∀ i, A i z ≤ b i
def pins (z : Vec) : Set ι := {i | A i z=b i}
def bounded := ∀ v : Vec, v ≠ 0 → ∃ i, 0 < A i v

lemma grows {z v : Vec} (h : 0 ≤ slope z v) {t : ℝ} (k : 0 ≤ t) :
    sqr z ≤ sqr (z+t • v) := by
  have r := mul_nonneg k h
  simp only [sqr, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold slope at r
  linarith only [r,sq_nonneg (t*v 0),sq_nonneg (t*v 1)]

theorem add_pin {z v : Vec} (h : room A b z) (dir : 0 ≤ slope z v)
    (block : ∃ i, 0 < A i v) (keep : ∀ i ∈ pins A b z, A i v=0) :
    ∃ w, room A b w ∧ sqr z ≤ sqr w ∧ pins A b z ⊂ pins A b w := by
  classical
  let T := Finset.univ.filter (fun i => 0 < A i v)
  obtain ⟨j,p⟩ := block
  have ne : T.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  obtain ⟨k,mn,least⟩ := Finset.exists_min_image T (fun i => (b i-A i z)/A i v) ne
  have pk := (Finset.mem_filter.mp mn).2
  let t := (b k-A k z)/A k v
  have pt : 0 ≤ t := div_nonneg (sub_nonneg.mpr (h k)) pk.le
  refine ⟨z+t • v,?_,grows dir pt,?_,?_⟩
  · intro i
    rw [map_add,map_smul,smul_eq_mul]
    rcases le_or_gt (A i v) 0 with d|d
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pt d)).trans (h i)
    have u : t*A i v ≤ b i-A i z :=
      (le_div_iff₀ d).mp (least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩))
    linarith only [u]
  · intro i m
    change A i _ = _
    rw [map_add,map_smul,keep i m,smul_zero,add_zero]
    exact m
  · intro g
    have hit : k ∈ pins A b (z+t • v) := by
      change A k _ = _
      rw [map_add,map_smul,smul_eq_mul,show t*A k v=b k-A k z from div_mul_cancel₀ _ pk.ne']
      ring
    exact pk.ne' (keep k (g hit))

theorem extreme (bound : bounded A) {z : Vec} (hz : room A b z) :
    ∃ w, room A b w ∧ sqr z ≤ sqr w ∧
      ∀ v : Vec, (∀ i ∈ pins A b w, A i v=0) → v=0 := by
  classical
  let T : Set (Set ι) := {U | ∃ w, room A b w ∧ sqr z ≤ sqr w ∧ pins A b w=U}
  obtain ⟨S,⟨w,u,g,rfl⟩,top⟩ := Set.Finite.exists_maximalFor id T
    (Set.toFinite _) ⟨_,z,hz,le_rfl,rfl⟩
  refine ⟨w,u,g,?_⟩
  intro v k
  by_contra ne
  have ban (d : Vec) (p : d ≠ 0) (s : 0 ≤ slope w d)
      (a : ∀ i ∈ pins A b w, A i d=0) : False := by
    obtain ⟨w',r,l,t⟩ := add_pin A b u s (bound d p) a
    exact t.2 (top (show pins A b w' ∈ T from ⟨w',r,g.trans l,rfl⟩) t.1)
  rcases le_total 0 (slope w v) with d|d
  · exact ban v ne d k
  apply ban (-v) (neg_ne_zero.mpr ne)
  · simp only [slope,Pi.neg_apply,mul_neg]
    unfold slope at d
    linarith
  intro i t
  rw [map_neg,k i t,neg_zero]

omit [Fintype ι] in
theorem pick {S : Set ι} (sep : ∀ v : Vec, (∀ i ∈ S, A i v=0) → v=0)
    (n : ℕ) (V : Submodule ℝ Vec) (h : finrank ℝ V ≤ n) :
    ∃ j : Fin n → ι, (∀ i, j i ∈ S) ∧ ∀ v ∈ V, (∀ i, A (j i) v=0) → v=0 := by
  have hit (v : Vec) (nv : v ≠ 0) : ∃ i ∈ S, A i v ≠ 0 := by
    by_contra! b
    exact nv (sep v b)
  induction n generalizing V with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
    intro v a _
    by_contra e
    have z := Submodule.finrank_lt_finrank_of_lt
      (show (⊥ : Submodule ℝ Vec) < V from bot_lt_iff_ne_bot.mpr
        (fun t => e (by rwa [t,Submodule.mem_bot] at a)))
    omega
  | succ n ih =>
    by_cases zero : V=⊥
    · obtain ⟨i,t,_⟩ := hit (fun _ => 1) (by intro e;simpa using congrFun e 0)
      exact ⟨fun _ => i,fun _ => t,fun v a _ => by rwa [zero,Submodule.mem_bot] at a⟩
    obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp zero
    obtain ⟨i,t,k⟩ := hit v nv
    have lt : V ⊓ LinearMap.ker (A i) < V := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro z
      exact k ((show v ∈ V ⊓ LinearMap.ker (A i) from z hv).2)
    obtain ⟨w,a,g⟩ := ih _ (show finrank ℝ ↥(V ⊓ LinearMap.ker (A i)) ≤ n by
      have := Submodule.finrank_lt_finrank_of_lt lt
      omega)
    refine ⟨Fin.cons i w,?_,?_⟩
    · intro l;refine Fin.cases ?_ (fun j => ?_) l
      · exact t
      simpa using a j
    intro x m j
    exact g x ⟨m,by simpa using j 0⟩ (fun l => by simpa using j l.succ)

#print axioms extreme
#print axioms pick
end Five.Vertex13
