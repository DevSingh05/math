import SpinExampleReal

/-! From the finite moving-angle block to all points of its closed real box. -/
noncomputable section
namespace Five.SpinExample
open Tetra Box7 Box7.Pack Cells Atlas EndView
set_option maxRecDepth 18000
set_option maxHeartbeats 4400000

def included (x : Cells.E) :=
  ∀ i, grid N block.lo i ≤ x i ∧ x i ≤ grid N block.hi i

lemma round {x : Cells.E} (h : included x) :
    ∃ z, InBox z block ∧ ∀ i, |x i-grid N z i| ≤ 0.000000000001 := by
  let z : Node := fun i => ⌊x i*(1000000000000:ℝ)+1/2⌋
  have err (i) : |(z i:ℝ) - x i*1000000000000| ≤ 1/2 := by
    have lo := Int.floor_le (x i*(1000000000000:ℝ)+1/2)
    have hi := Int.lt_floor_add_one (x i*(1000000000000:ℝ)+1/2)
    rw [abs_le]
    unfold z
    constructor <;> linarith only [lo,hi]
  refine ⟨z,?_,?_⟩
  · intro i
    have l := h i
    norm_num [grid,N] at l
    have u : (block.lo i:ℝ)-1 < z i := by linarith only [l,abs_le.mp (err i)]
    have v : (z i:ℝ) < block.hi i+1 := by linarith only [l,abs_le.mp (err i)]
    have a : block.lo i-1 < z i := by exact_mod_cast u
    have b : z i < block.hi i+1 := by exact_mod_cast v
    omega
  · intro i
    norm_num [grid,N,abs_le]
    constructor <;> linarith only [abs_le.mp (err i)]

lemma to_box {x : Cells.E} (h : included x) :
    CornerHull.Enclosed N block (geom x) := by
  have v (i) : (((block.lo i:ℚ)/N:ℚ):ℝ) ≤ x i ∧
      x i ≤ (((block.hi i:ℚ)/N:ℚ):ℝ) := by push_cast; exact h i
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gridQ,geom,data] <;> exact h _

lemma all_full {x : Cells.E} (h : included x) : Meter.Full (geom x) :=
  VerifiedBoxes.independent_base (to_box h) (by decide +kernel) (by decide +kernel)

private lemma mulAbs {a b : ℝ} (pa : |a| ≤ 1) (pb : |b| ≤ 0.000000000001) :
    |a*b| ≤ 0.000000000001 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) pa).trans pb

private lemma rotate {p q e : ℝ} (u : p^2+q^2=1) (v : e^2=1)
    {x x' : Cells.E} (m : ∀ i, |x i-x' i| ≤ 0.000000000001) (i : Vertex) :
    |turnX x p q i - turnX x' p q i| ≤ 0.000000000002 ∧
    |turnY x p q e i - turnY x' p q e i| ≤ 0.000000000002 := by
  have near (j : Fin 3) : |ix x j i - ix x' j i| ≤ 0.000000000001 := by
    norm_num at m
    fin_cases i <;> fin_cases j <;> norm_num [ix,data] <;> exact m _
  have ap : |p| ≤ 1 := by apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [sq_nonneg q]
  have aq : |q| ≤ 1 := by apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [sq_nonneg p]
  have ae : |e| = 1 := (sq_eq_sq₀ (abs_nonneg e) zero_le_one).mp (by rw [sq_abs,v,one_pow])
  constructor
  · unfold turnX
    rw [add_sub_add_comm,←mul_sub,←mul_sub]
    exact (abs_add_le _ _).trans (by linarith only [mulAbs ap (near 1),mulAbs aq (near 2)])
  · unfold turnY
    rw [←mul_sub,abs_mul,ae,one_mul,sub_sub_sub_comm,←mul_sub,←mul_sub]
    exact (abs_sub _ _).trans (by linarith only [mulAbs ap (near 2),mulAbs aq (near 1)])

private lemma prodChange {a b x y : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 2)
    (ab : |a-b| ≤ 0.000000000001) (xy : |x-y| ≤ 0.000000000002) :
    |a*x-b*y| ≤ 0.000000000004 := by
  rw [show a*x-b*y=a*(x-y)+(a-b)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [(mul_le_of_le_one_left (abs_nonneg _) ha).trans xy,
    mul_le_mul ab hy (abs_nonneg _) (by norm_num)]

private lemma range {x : Cells.E} (h : included x) :
    (∀ i, |x i| ≤ 1) ∧ 0.5 ≤ x 1 ∧ |1-x 0| ≤ 1 := by
  have sq (i) : |x i| ≤ 1 := by
    have a := h i
    rw [abs_le]
    fin_cases i <;> norm_num [grid,block,N] at a ⊢ <;> constructor <;> linarith
  refine ⟨sq,?_,?_⟩
  · have a := h 1;norm_num [grid,block,N] at a;linarith
  · have a := h 0;norm_num [grid,block,N] at a;rw [abs_le];constructor <;> linarith

lemma grid_included {z : Node} (h : InBox z block) : included (grid N z) := by
  intro i
  have p : (0:ℝ) ≤ N := by positivity
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (h i).1) p,
    div_le_div_of_nonneg_right (by exact_mod_cast (h i).2) p⟩

private lemma length {p q e : ℝ} (u : p^2+q^2=1) (v : e^2=1)
    {x : Cells.E} (h : included x) (i : Vertex) :
    |turnX x p q i| ≤ 2 ∧ |turnY x p q e i| ≤ 2 := by
  have grad (j : Fin 3) : |ix x j i| ≤ 1 := by
    have b := (range h).1
    fin_cases i <;> fin_cases j <;> norm_num [ix,data] <;> exact b _
  have ap : |p| ≤ 1 := by apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [sq_nonneg q]
  have aq : |q| ≤ 1 := by apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [sq_nonneg p]
  have ae : |e| = 1 := (sq_eq_sq₀ (abs_nonneg e) zero_le_one).mp (by rw [sq_abs,v,one_pow])
  have r {a : ℝ} (pa : |a| ≤ 1) (j : Fin 3) : |a*ix x j i| ≤ 1 := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) pa).trans (grad j)
  constructor
  · exact (abs_add_le _ _).trans (by linarith only [r ap 1,r aq 2])
  · unfold turnY
    rw [abs_mul,ae,one_mul]
    exact (abs_sub _ _).trans (by linarith only [r ap 2,r aq 1])

abbrev rate : ℝ := 1.007223839

theorem real_fit {x : Cells.E} (h : included x) :
    ∃ p q e : ℝ, p^2+q^2=1 ∧ e^2=1 ∧
      clears (x 0) (x 1) rate (turnX x p q) (turnY x p q e) := by
  obtain ⟨z,m,w⟩ := round h
  obtain ⟨p,q,e,u,v,f⟩ := adaptive m
  have h' := grid_included m
  have low := (range h').2.1
  have pos : 0 < grid N z 1 := by linarith only [low]
  have clear := (EndView.shift pos (X:=turnX (grid N z) p q)
    (Y:=turnY (grid N z) p q e) (a:=grid N z 0) (s:=(R:ℝ))).mpr f
  refine ⟨p,q,e,u,v,?_⟩
  intro i j k
  let A := fee (x 0) (x 1) (turnX x p q) (turnY x p q e) i j k
  let B := fee (grid N z 0) (grid N z 1) (turnX (grid N z) p q) (turnY (grid N z) p q e) i j k
  have d (l) := rotate u v w l
  have g (l) := length u v h' l
  have r (l) := prodChange ((range h).1 1) (g l).1 (w 1) (d l).1
  have t := prodChange ((range h).1 0) (g i).2 (w 0) (d i).2
  have s := prodChange (range h).2.2 (g j).2
    (show |(1-x 0)-(1-grid N z 0)| ≤ 0.000000000001 by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact w 0)
    (d j).2
  have gap : A ≤ B+0.000000000018 := by
    unfold A B fee
    linarith only [abs_le.mp (r j),abs_le.mp (r i),abs_le.mp t,abs_le.mp s,abs_le.mp (d k).2]
  change rate * A ≤ x 1
  have full : (R:ℝ)*B ≤ grid N z 1 := clear i j k
  norm_num [rate,R] at full ⊢
  linarith only [full,gap,low,abs_le.mp (w 1)]

theorem continuous_box {x : Cells.E} (h : included x) :
    Meter.Full (geom x) ∧ rate ≤ FourVertex.number (hull (geom x)) ∧
    FourVertex.passes (hull (geom x)) Origin.scale := by
  obtain ⟨p,q,e,u,v,m⟩ := real_fit h
  have witness := EndView.fit u v (by linarith only [(range h).2.1] : 0<x 1) m
  have f := all_full h
  have l := Five.lower f (by norm_num [rate]) witness
  have j : Origin.scale < rate := by unfold rate;linarith only [Origin.scale_interval.2]
  exact ⟨f,l,Uniform.passes_below f (by linarith only [Origin.scale_interval.1]) (j.trans_le l)⟩

#print axioms real_fit
#print axioms continuous_box
end Five.SpinExample

noncomputable section
namespace Five.SpinExample
open Tetra Box7 Box7.Pack Cells Atlas
set_option maxHeartbeats 2600000

/-- The two incompatible examples each have five genuine extreme vertices. -/
theorem extreme (b : Bool) : Passage5.Extreme (geom (grid N (sample b))) := by
  have chk : ∀ w : Bool, ∀ i : Vertex, ∃ l : Fin 3, ∃ s : Bool,
      ∀ j : Fin 4, (if s then (1:ℚ) else -1) * gridQ N (sample w) (i.succAbove j) l <
        (if s then (1:ℚ) else -1) * gridQ N (sample w) i l := by decide +kernel
  let P := geom (grid N (sample b))
  have coords (i : Vertex) (l : Fin 3) : (gridQ N (sample b) i l : ℝ) = P i l := by
    unfold P;rw [←gridQ_cast];fin_cases l <;> rfl
  intro i m
  obtain ⟨l,s,t⟩ := chk b i
  let f := (if s then (1:ℝ) else -1) • EuclideanSpace.proj (𝕜:=ℝ) l
  have v (j : Fin 4) : f (P (i.succAbove j)) < f (P i) := by
    have a := (Rat.cast_lt (K:=ℝ)).mpr (t j)
    push_cast at a
    rw [coords,coords] at a
    change (if s then (1:ℝ) else -1)*(P (i.succAbove j) l) <
      (if s then (1:ℝ) else -1)*(P i l)
    cases s <;> simpa using a
  have h : body (P ∘ i.succAbove) ⊆ {x | f x < f (P i)} :=
    convexHull_min (Set.range_subset_iff.mpr v) (convex_halfSpace_lt f.toLinearMap.isLinear _)
  exact (lt_irrefl (f (P i))) (h m)

/-- On the same closed real box the adaptive fit beats 1.007, while
no shared horizontal direction can attain 1.007 at both endpoints. -/
theorem separation :
    (∀ x, included x → 1.007223839 ≤ FourVertex.number (hull (geom x))) ∧
    ¬ ∃ p q : ℝ, p^2+q^2=1 ∧ ∀ b, ∃ e : ℝ, e^2=1 ∧
        TriangleFit (sample b) p q e 1.007 := by
  refine ⟨fun _ h => (continuous_box h).2.1,?_⟩
  rintro ⟨p,q,u,t⟩
  apply no_common u
  intro b
  obtain ⟨e,h,k⟩ := t b
  exact ⟨e,1.007,h,le_rfl,k⟩
#print axioms extreme
#print axioms separation
end Five.SpinExample
