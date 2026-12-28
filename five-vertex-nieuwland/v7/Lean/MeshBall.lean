import MeshLengths

/-! A uniform interior ball on the diameter-five mesh.  The estimate uses only
the first four points and the necessary integer tests, so it covers the entire
enumeration before the additional noncoplanarity tests. -/

noncomputable section
namespace Five.Mesh
open Tetra Metric
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem inverse_bound {a h x b u : ℝ}
    (al : 1 ≤ a) (ar : a ≤ 4) (xl : 1 ≤ x) (xr : x ≤ 4)
    (bh : |b| + 1 ≤ h) (hu : 1 ≤ |u|) (r s t : ℝ)
    (hr : |r| ≤ 1/9) (hs : |s| ≤ 1/9) (ht : |t| ≤ 1/9) :
    ∃ i j k : ℝ, |i| ≤ 1/5 ∧ |i+j+k| ≤ 1/5 ∧ |j| ≤ 1/5 ∧ |k| ≤ 1/5 ∧
      5*i+a*j+x*k = r ∧ h*j+b*k = s ∧ u*k = t := by
  have up : 0 < |u| := by linarith only [hu]
  have hp : 0 < h := by linarith only [bh,abs_nonneg b]
  let k := t/u
  let j := (s-b*k)/h
  let i := (r-a*j-x*k)/5
  have hk : |k| ≤ 1/9 := by
    rw [show k=t/u from rfl,abs_div,div_le_iff₀ up]
    linarith only [hu,ht]
  have hj : |j| ≤ 1/9 := by
    rw [show j=(s-b*k)/h from rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have q := abs_add_le s (-(b*k))
    rw [abs_neg,abs_mul] at q
    rw [sub_eq_add_neg]
    linarith only [q,hs,bh,mul_le_mul_of_nonneg_left hk (abs_nonneg b)]
  have first (d e : ℝ) (hd : |d| ≤ 4) (he : |e| ≤ 4) :
      |(r-d*j-e*k)/5| ≤ 1/5 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5),div_le_iff₀ (by norm_num : (0:ℝ)<5)]
    have q := abs_add_le (r+ -(d*j)) (-(e*k))
    have p := abs_add_le r (-(d*j))
    rw [abs_neg,abs_mul] at p q
    rw [sub_eq_add_neg,sub_eq_add_neg]
    linarith only [hr,p,q,mul_le_mul hd hj (abs_nonneg j) (by norm_num),
      mul_le_mul he hk (abs_nonneg k) (by norm_num)]
  refine ⟨i,j,k,first a x (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith),?_,by linarith only [hj],by linarith only [hk],?_,?_,?_⟩
  · rw [show i+j+k=(r-(a-5)*j-(x-5)*k)/5 by unfold i;ring]
    apply first <;> rw [abs_le] <;> constructor <;> linarith
  · unfold i; ring
  · unfold j; rw [mul_div_cancel₀ _ hp.ne'];ring
  · unfold k; rw [mul_div_cancel₀ _ (abs_pos.mp up)]

private theorem constraints {z : Fin 8 → ℤ}
    (hz : conditions (z 0) (z 1) (z 2,z 3,z 4) (z 5,z 6,z 7)) :
    1 ≤ (z 0:ℝ) ∧ (z 0:ℝ) ≤ 4 ∧ 1 ≤ (z 2:ℝ) ∧ (z 2:ℝ) ≤ 4 ∧
    |(z 3:ℝ)| + 1 ≤ (z 1:ℝ) ∧ 1 ≤ |(z 4:ℝ)| := by
  obtain ⟨ha,hh,⟨hx,hu,hb,hd,_⟩,_⟩ := hz
  change 0 < z 2 at hx
  change z 4 ≠ 0 at hu
  change z 3 ^ 2 + z 4 ^ 2 < z 1 ^ 2 at hb
  have da : z 0 ^ 2 + z 1 ^ 2 < 25 := hd _ (by simp [ds])
  have dx : z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 < 25 := hd _ (by simp [ds])
  have ar : z 0 < 5 := by nlinarith only [da,sq_nonneg (z 0-5),sq_nonneg (z 1)]
  have xr : z 2 < 5 := by nlinarith only [dx,sq_nonneg (z 2-5),sq_nonneg (z 3),sq_nonneg (z 4)]
  have br : |z 3| < z 1 := by
    have e : |z 3| < |z 1| := sq_lt_sq.mp (by linarith only [hb,sq_nonneg (z 4)])
    rwa [abs_of_pos hh] at e
  have up : 0 < |z 4| := abs_pos.mpr hu
  exact_mod_cast (show 1 ≤ z 0 ∧ z 0 ≤ 4 ∧ 1 ≤ z 2 ∧ z 2 ≤ 4 ∧
    |z 3| + 1 ≤ z 1 ∧ 1 ≤ |z 4| by omega)

theorem center_large {z : Fin 8 → ℤ}
    (hz : conditions (z 0) (z 1) (z 2,z 3,z 4) (z 5,z 6,z 7)) :
    ∃ c : Space, Metric.closedBall c (1/45) ⊆ hull (Cells.geom (Cells.grid 5 z)) := by
  obtain ⟨a0,a1,x0,x1,hb,hu⟩ := constraints hz
  let P := Cells.geom (Cells.grid 5 z)
  let c : Space := ∑ i, (1/5:ℝ) • P i
  refine ⟨c,?_⟩
  intro v hv
  have small (l : Fin 3) : |5*(v l-c l)| ≤ 1/9 := by
    rw [mem_closedBall,dist_eq_norm] at hv
    have q := (v-c).norm_apply_le l
    rw [Real.norm_eq_abs] at q
    change |v l-c l| ≤ ‖v-c‖ at q
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith only [q,hv]
  obtain ⟨i,j,k,hi,hs,hj,hk,e,f,g⟩ := inverse_bound
    a0 a1 x0 x1 hb hu _ _ _ (small 0) (small 1) (small 2)
  let u : Vertex → ℝ := ![-(i+j+k),i,j,k,0]
  have tot : ∑ t,u t = 0 := by simp [u,Fin.sum_univ_five];ring
  have lo (t : Vertex) : -(1/5) ≤ u t := by
    rw [abs_le] at hi hs hj hk
    fin_cases t <;> simp [u] <;> linarith
  have rep : (∑ t,u t • P t)= v-c := by
    ext t
    fin_cases t <;>
      norm_num [u,P,Cells.geom,Cells.data,Cells.grid,Fin.sum_univ_five] <;>
      linarith only [e,f,g]
  let w := fun t => (1/5:ℝ)+u t
  have sum : ∑ t,w t = 1 := by
    simp only [w,Finset.sum_add_distrib,tot]
    norm_num [Vertex]
  have nn : ∀ t ∈ Finset.univ, 0 ≤ w t := by
    intro t _
    unfold w
    linarith only [lo t]
  have hit : ∑ t,w t • P t = v := by
    simp only [w,add_smul,Finset.sum_add_distrib,rep]
    change c+(v-c)=v
    abel
  rw [← hit]
  exact (convex_convexHull ℝ _).sum_mem nn sum (fun t _ => subset_convexHull _ _ (Set.mem_range_self t))

theorem center {z : Fin 8 → ℤ}
    (hz : conditions (z 0) (z 1) (z 2,z 3,z 4) (z 5,z 6,z 7)) :
    ∃ c : Space, Metric.closedBall c (1/100) ⊆ hull (Cells.geom (Cells.grid 5 z)) := by
  obtain ⟨c,h⟩ := center_large hz
  exact ⟨c,(Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/100 ≤ 1/45)).trans h⟩

#print axioms center_large
#print axioms center
end Five.Mesh
