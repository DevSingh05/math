import SpinExample

/-! The moving law applies throughout the closed real chart box.
At both endpoint shapes, one fixed spin cannot do the same job. -/
noncomputable section
namespace Five.SpinExample
open Tetra Box7 Box7.Pack Cells Atlas Spin8
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem screened : ∀ b, screenQ N (sample b) ∧ order (sample b) := by decide +kernel

theorem reduced (b : Bool) : Zone.Reduced (grid N (sample b)) := by
  have m : ∀ b i j, RatLocal.d2 N (sample b) i j ≤ 1 := by decide +kernel
  have d (i j : Vertex) : dist (geom (grid N (sample b)) i) (geom (grid N (sample b)) j) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,←RatLocal.d2_eq]
    exact_mod_cast m b i j
  refine ⟨⟨?_,?_,⟨3,?_⟩,d⟩,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i; rw [Real.norm_eq_abs]
    cases b <;> fin_cases i <;> norm_num [grid,N,sample]
  · cases b <;> norm_num [grid,N,sample]
  · cases b <;> norm_num [grid,N,sample,ix,data]
  · cases b <;> norm_num [grid,N,sample]

theorem endpoint (b : Bool) :
    Meter.Full (geom (grid N (sample b))) ∧
    (R:ℝ) ≤ FourVertex.number (hull (geom (grid N (sample b)))) := by
  have f := Box7.genuine (reduced b).1
  exact ⟨f,Five.lower f (by norm_num [R]) (all_fit (inside b))⟩

private lemma transfer {z : Node} {v : Rot} (ph : 0<z 1) (w : Rotor.good v)
    (b : ∀ i j k, Rotor.F v z i j k ≤ 0) :
    ∃ p q e : ℝ, p^2+q^2=1 ∧ e^2=1 ∧ Fits z p q e (R:ℝ) := by
  let D := Real.sqrt ((v.p:ℝ)^2+(v.q:ℝ)^2)
  have ld : (v.d:ℝ) ≤ D := Real.le_sqrt_of_sq_le (by exact_mod_cast w.2.1)
  have dp : 0 < D := lt_of_lt_of_le (by exact_mod_cast w.1) ld
  have unit : ((v.p:ℝ)/D)^2 + ((v.q:ℝ)/D)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  have sign : (v.e:ℝ)^2 = 1 := by exact_mod_cast w.2.2
  have pos : (0:ℝ)< z 1 := by exact_mod_cast ph
  refine ⟨_,_,_,unit,sign,?_⟩
  intro i j k
  have yz (a : Vertex) : ix (grid N z) 1 a = (y z a:ℝ)/1000000000000 ∧
      ix (grid N z) 2 a = (t z a:ℝ)/1000000000000 := by
    fin_cases a <;> norm_num [y,t,ix,grid,data,N]
  have g := (Int.cast_le (R:=ℝ)).mpr (b i j k)
  unfold Rotor.F cost X Y at g
  push_cast at g
  simp only [EndView.fee,EndView.turnX,EndView.turnY,(yz i).1,(yz i).2,
    (yz j).1,(yz j).2,(yz k).1,(yz k).2]
  norm_num [grid,N,R]
  field_simp
  linarith only [g,mul_le_mul_of_nonneg_right ld pos.le]

theorem adaptive {z : Node} (h : InBox z block) :
    ∃ p q e : ℝ, p^2+q^2=1 ∧ e^2=1 ∧ TriangleFit z p q e (R:ℝ) := by
  have a := Rotor.sound_at h certified
  have l := certified.1.trans_le (h 1).1
  obtain ⟨p,q,e,u,v,g⟩ := transfer l a.1 a.2
  have d : 0 < grid N z 1 := div_pos (by exact_mod_cast l) (by norm_num [N])
  exact ⟨p,q,e,u,v,(EndView.shift d).mp g⟩

#print axioms reduced
#print axioms endpoint
#print axioms adaptive
end Five.SpinExample
