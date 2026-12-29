import Chord12Both
noncomputable section
namespace Five.Chord12
open Tetra Metric Meter FourVertex Radon5 Passage5
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {P : Solid} {i j : Vertex}

theorem dichotomy (e : Extreme P) (diam : ∀ i j, dist (P i) (P j) ≤ 1)
    (b : Anchored P) : target < number (hull P) := by
  obtain ⟨r,h⟩ := find P
  by_cases small : ∀ i, rho ≤ |r i|
  · have nz (i) : r i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num [rho]) (small i))
    obtain ⟨s,w,u,i,j,d,g,l,t⟩ := two h e nz
    obtain ⟨Q,k,m,di,bq,q,z⟩ := orient e diam b w d
    have a (i) : rho ≤ |s i| := by rw [u];exact small i
    exact (crossing m di bq q a d g l t z).trans_eq k
  · push Not at small
    obtain ⟨j,t⟩ := small
    obtain ⟨i,_,g⟩ := Finset.exists_max_image Finset.univ (fun i => |r i|) Finset.univ_nonempty
    have a : 0.2499 ≤ |r i| := by
      have k := Finset.sum_le_sum (s:=Finset.univ.erase j)
        (fun x _ => g x (Finset.mem_univ _))
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ,nsmul_eq_mul] at k
      norm_num [Vertex] at k
      unfold rho at t
      linarith only [h.norm,k,t]
    have ne : i ≠ j := by rintro rfl;unfold rho at t;linarith
    obtain ⟨Q,k,m,di,bq,q,z⟩ := orient e diam b h ne
    obtain ⟨u,hb⟩ := bq.1
    have d := Thick.zsum ne q z
    have nz : 0 < |r i| := by linarith
    have zero : Q i 2 + (r j/r i)*Q j 2 = 0 := by
      have ni := abs_pos.mp nz
      field_simp
      linarith only [d]
    have db : |r j/r i| ≤ 4.01*rho := by
      rw [abs_div,div_le_iff₀ nz]
      unfold rho at *;linarith
    obtain ⟨W,v,_,dw,bw,fw,link⟩ := thin_transfer m di hb (by norm_num) ne z zero db (by norm_num [rho])
    have w : closedBall v (1/1000) ⊆ hull W :=
      (closedBall_subset_closedBall (by norm_num)).trans bw
    exact (link target (by norm_num [target]) (flattened dw w fw)).trans_eq k

theorem universal (P : Solid) (f : Full P) : target < number (hull P) := by
  rcases lt_or_ge (number (hull P)) 1.0073 with low|hi
  · obtain ⟨x,g,hx,kx⟩ := Cells.normalized f low
    let X := Cells.ix x 0
    let Y := Cells.ix x 1
    let Z := Cells.ix x 2
    rw [Cells.geom_eq] at hx kx
    let Q := Flat.geom X Y Z
    have kg : Full Q := hx
    have k : number (hull Q) = number (hull P) := kx
    have cut : 1.0073 < goal := by linarith only [PassageFive.gap]
    have corners := TightBox.extreme_below kg (k.trans_lt (low.trans cut))
    have diam (i j) : dist (Q i) (Q j) ≤ 1 := by
      have s := g.1.2.2.2.2.2.2.2.2.2 i j
      apply le_of_sq_le_sq _ zero_le_one
      rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
      simp only [Real.dist_eq,sq_abs]
      exact s
    have thick := Shape12.thickness g.1 (lt_trans (by norm_num : (0:ℝ) < 1/260) g.2.1) kg (k.trans_lt low)
    exact (dichotomy corners diam (anchored g.1 (lt_trans (by norm_num : (0:ℝ) < 1/260) g.2.1) thick.2)).trans_eq k
  · exact lt_of_lt_of_le (by norm_num [target]) hi

#print axioms dichotomy
#print axioms universal
end Five.Chord12
