import Trial16Atlas
/-! A full coordinate cube around the upper end of the height slabs.
The center is rational. The comparison is at the exact algebraic scale. -/
noncomputable section
namespace Five.Trial16
open Tetra FourVertex Box7 Real Cells LargerMetric
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 6400000
set_option maxRecDepth 36000

def tip : Cells.E := ![0.5,0.8660254,0.5,0.288675135,0.64525335,0.5,0.288675135,-0.64525335]
def cube (x : Cells.E) := ∀ i, |x i-tip i| ≤ (if i=0 then 0.000018 else 0.00001)

lemma perturbed {x : Cells.E} (h : cube x) (i : Vertex) :
    dist (geom x i) (geom tip i) ≤ 0.000022 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  have bd (k : Fin 8) (g : k≠0) : (x k-tip k)^2≤(0.00001:ℝ)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [g] using h k) 2
  have hd : (x 0-tip 0)^2≤(0.000018:ℝ)^2 := by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h 0) 2
  have top (k : Fin 8) : (x k-tip k)^2≤(0.000018:ℝ)^2 := by
    by_cases g : k=0
    · subst k;exact hd
    linarith only [bd k g]
  fin_cases i <;> norm_num [geom,data] <;>
    linarith only [top 0,bd 1 (by decide),bd 2 (by decide),bd 3 (by decide),
      bd 4 (by decide),bd 5 (by decide),bd 6 (by decide),bd 7 (by decide)]


lemma reading {x : Cells.E} (h : cube x) (i j : Vertex) {a : ℝ}
    (b : dist (geom tip i) (geom tip j)^2 ≤ 1.01)
    (k : |18*dist (geom tip i) (geom tip j)^2-a| ≤ 0.0001) :
    Near (18*dist (geom x i) (geom x j)^2) a := by
  let u := geom x
  let v := geom tip
  have h1 := dist_triangle (u i) (v i) (u j)
  have h2 := dist_triangle (v i) (v j) (u j)
  have h3 := dist_triangle (v i) (u i) (v j)
  have h4 := dist_triangle (u i) (u j) (v j)
  rw [dist_comm (v i) (u i)] at h3
  rw [dist_comm (v j) (u j)] at h2
  have t (z : Vertex) : dist (u z) (v z) ≤ 0.000022 := perturbed h z
  let p := dist (u i) (u j)
  let q := dist (v i) (v j)
  have d : |p-q| ≤ 0.000044 := by
    rw [abs_le];unfold p q;constructor <;> linarith only [h1,h2,h3,h4,t i,t j]
  change q^2≤_ at b
  change |18*q^2-a|≤_ at k
  have bq : q≤1.01 := by nlinarith only [b]
  have e : |p+q|≤2.03 := by
    rw [abs_le];constructor <;> linarith only [bq,abs_le.mp d,
      show 0≤p from dist_nonneg,show 0≤q from dist_nonneg]
  have m := mul_le_mul d e (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at m
  change |18*p^2-a| ≤ _
  rw [abs_le]
  constructor <;> linarith only [m,abs_le.mp k]

theorem close {x : Cells.E} (h : cube x) : rigid (geom x) := by
  let Q := fun i => Real.sqrt 18 • geom x i
  have rp : 0 < Real.sqrt 18 := by positivity
  have eq : number (hull Q) = number (hull (geom x)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (geom x)
  have z (i j : Vertex) : dist (Q i) (Q j)^2=18*dist (geom x i) (geom x j)^2 := by
    simp only [Q,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤18)]
  have m : Nine Q theta := by
    obtain ⟨e,f⟩ := Origin.verified.height
    have z1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.580541467906) e 2
    have z2 := pow_le_pow_left₀ (by linarith : 0≤theta) f 2
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (intro i;fin_cases i)
    all_goals rw [z];apply reading h
    all_goals rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    all_goals norm_num [geom,data,tip,Real.dist_eq,sq_abs,abs_le]
    all_goals constructor <;> linarith only [z1,z2]
  refine ⟨(Passage5.distance_nine _ m).1.trans_eq eq,fun r => ?_⟩
  exact Box7.pull _ _ rp (AffineIsometryEquiv.refl ℝ Space) (Equiv.refl Vertex)
    (Passage5.metric_nine _ m (eq.trans_le r)).1
#print axioms close
end Five.Trial16
