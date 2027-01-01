import Geometry26
/-! Polarize oriented areas before interpolation. The translation
can vary between corners but is common to all moving points. -/
noncomputable section
namespace Five.Tree26
open Tetra FourVertex Tetra.Expansion
set_option maxHeartbeats 5500000
set_option maxRecDepth 36000

abbrev Mass := Fin 4 → ℝ
def mean (w : Mass) (x : Fin 4 → Plane) : Plane := ∑ i, w i • x i

lemma detsum (w : Mass) (x y : Fin 4 → Plane) :
    Box7.area (mean w x) (mean w y) =
      ∑ i, ∑ j, w i*w j*Box7.area (x i) (y j) := by
  simp only [mean,Box7.area,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma mixed {w : Mass} {x y : Fin 4 → Plane} (p : ∀ i, 0≤w i) (s : ∑ i,w i=1)
    (m : ∀ i j, j ≤ i → 0 < Box7.area (x i) (y j)+Box7.area (x j) (y i)) :
    0<Box7.area (mean w x) (mean w y) := by
  have g (i j) : 0<Box7.area (x i) (y j)+Box7.area (x j) (y i) := by
    rcases le_total j i with a|a
    · exact m i j a
    rw [add_comm];exact m j i a
  have e : ∃ i,0<w i := by
    by_contra! k
    linarith only [Finset.sum_nonpos (s:=Finset.univ) (fun i _ => k i),s]
  obtain ⟨i,t⟩ := e
  have v : 0 < ∑ j, ∑ k, w j*w k*(Box7.area (x j) (y k)+Box7.area (x k) (y j)) := by
    refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (p j) (p k)) (g j k).le) ⟨i,Finset.mem_univ _,?_⟩
    exact Finset.sum_pos' (fun k _ => mul_nonneg (mul_nonneg t.le (p k)) (g i k).le)
      ⟨i,Finset.mem_univ _,mul_pos (mul_pos t t) (g i i)⟩
  simp only [mul_add,Finset.sum_add_distrib] at v
  have u : (∑ j,∑ k,w j*w k*Box7.area (x k) (y j)) = Box7.area (mean w x) (mean w y) := by
    rw [Finset.sum_comm,detsum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (w k)]
  rw [u,←detsum] at v
  linarith only [v]

lemma pair_id (x y : Pt) : (det x y:ℝ) = Box7.area (cast x) (cast y) := by
  simp [det,Box7.area,cast]

lemma rescale (x y : Plane) (s : ℝ) :
    Box7.area (s • x) (s • y)=s^2*Box7.area x y := by
  simp [Box7.area];ring

def delta (p : Node) (v : Label) (a k : Vertex) (i : Fin 4) :=
  diff v a k (corners p i) (shift v i)

theorem inequality {p : Node} {v : Label} (g : good p v) (a k : Vertex)
    (w : Mass) (p0 : ∀ i,0≤w i) (s : ∑ i,w i=1) :
    0 < Box7.area (mean w (delta p v (v.path a) k))
      (mean w (delta p v (v.path (v.next a)) k)) := by
  apply mixed p0 s
  intro i j ord
  have h := g.2.2 a k i j ord
  unfold pair at h
  have f := (Int.cast_pos (R:=ℝ)).mpr h
  simp only [Int.cast_add,pair_id,identify g,rescale,←mul_add] at f
  exact pos_of_mul_pos_right f (sq_nonneg _)
#print axioms mixed
#print axioms inequality
end Five.Tree26
