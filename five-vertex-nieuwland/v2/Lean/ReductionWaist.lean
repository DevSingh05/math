import PlaneSwitch
import CoreBall
noncomputable section
namespace Five.Radon5
open Tetra FourVertex Meter Metric Passage5
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

theorem dichotomy {P : Solid} {c : Space} (e : Extreme P)
    (diam : ∀ i j, dist (P i) (P j) ≤ 1)
    (b : closedBall c (1/10^15) ⊆ hull P) : Prepared P := by
  obtain ⟨r,h⟩ := find P
  by_cases small : ∀ i, (1:ℝ)/10^500 ≤ |r i|
  · have nz (i) : r i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) (small i))
    obtain ⟨s,w,u,i,j,d,g,l,t⟩ := two h e nz
    obtain ⟨Q,v,f,k,m,ball,q,z⟩ := orient e diam b w d
    have a (i) : 1/10^500 ≤ |s i| := by rw [u];exact small i
    exact ⟨Q,_,v,_,f,k,.inl (crossing m ball q a d g l t z)⟩
  · push Not at small
    obtain ⟨j,t⟩ := small
    obtain ⟨i,_,g⟩ := Finset.exists_max_image Finset.univ (fun i => |r i|) Finset.univ_nonempty
    have a : 1/5 ≤ |r i| := by
      have k := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => g j hj)
      rw [h.norm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
      norm_num [Vertex] at k
      linarith
    have d : i ≠ j := by rintro rfl;linarith
    obtain ⟨Q,v,f,k,m,ball,q,z⟩ := orient e diam b h d
    exact ⟨Q,_,v,_,f,k,.inr (near_plane m ball q t a d z)⟩

theorem prepare {P : Solid} (f : Full P) (low : number (hull P) < 1.0073) :
    Prepared P := by
  obtain ⟨X,Y,Z,g,k⟩ := confine f low
  let Q := Flat.geom X Y Z
  have kg : Full Q := genuine g
  have cut : 1.0073 < goal := by linarith only [PassageFive.gap]
  have corners := TightBox.extreme_below kg (k.trans_lt (low.trans cut))
  obtain ⟨c,b⟩ := ball_in g
  have diam (i j) : dist (Q i) (Q j) ≤ 1 := by
    have s := g.1.2.2.2.2.2.2.2.2.2 i j
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
    simp only [Real.dist_eq,sq_abs]
    exact s
  obtain ⟨B,A,w,D,h,t,u⟩ := dichotomy corners diam b
  exact ⟨B,A,w,D,h,t.trans k,u⟩

#print axioms dichotomy
#print axioms prepare
end Five.Radon5
