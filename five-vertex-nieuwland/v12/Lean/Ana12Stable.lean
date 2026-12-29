import Ana12

/-! Full-dimensional neighborhoods, allowing independent changes
to all five vertices and in particular to the equatorial triangle. -/
noncomputable section
namespace Five.Ana12
open Tetra FourVertex Metric
set_option maxHeartbeats 4300000
set_option maxRecDepth 34000
variable {e x y h u v b r t w : ℝ}

lemma weight {z α β : ℝ} (sgn : e^2=1) (pos : 0 < w) (ph : 4*w ≤ h)
    (pb : 4*w ≤ b) (small : z^2 ≤ w^2) (p : α=max 0 (-(e*z))/h)
    (q : β=max 0 (e*z)/b) :
    0 ≤ α ∧ 0 ≤ β ∧ α+β≤1/4 ∧ α*(-e*h)+β*(e*b)=z := by
  have lo : 0<h := by linarith
  have hi : 0<b := by linarith
  have a : 0 ≤ α := by rw [p];exact div_nonneg (le_max_left _ _) lo.le
  have c : 0 ≤ β := by rw [q];exact div_nonneg (le_max_left _ _) hi.le
  have sum : α*h + β*b = |e*z| := by
    rw [p,q,div_mul_cancel₀ _ lo.ne',div_mul_cancel₀ _ hi.ne']
    rcases le_total 0 (e*z) with s0|s0
    · rw [abs_of_nonneg s0,max_eq_left (by linarith),max_eq_right s0,zero_add]
    rw [abs_of_nonpos s0,max_eq_right (by linarith),max_eq_left s0,add_zero]
  have target : β*b-α*h=e*z := by
    rw [p,q,div_mul_cancel₀ _ lo.ne',div_mul_cancel₀ _ hi.ne']
    rcases le_total 0 (e*z) with s0|s0
    · rw [max_eq_right s0,max_eq_left (by linarith),sub_zero]
    rw [max_eq_left s0,max_eq_right (by linarith),zero_sub,neg_neg]
  have sz : |e*z| ≤ w := by
    apply le_of_sq_le_sq _ pos.le
    rw [sq_abs,mul_pow,sgn,one_mul];exact small
  refine ⟨a,c,?_,?_⟩
  · apply le_of_mul_le_mul_right _ pos
    linarith only [sz,sum,mul_le_mul_of_nonneg_left ph a,mul_le_mul_of_nonneg_left pb c]
  linear_combination e*target+z*sgn

theorem ball (sgn : e^2=1) (pos : 0 < w) (small : w ≤ 1/4)
    (ph : 4*w ≤ h) (pb : 4*w ≤ b)
    (rad : x^2+y^2 ≤ (1/2:ℝ)^2) (off : u^2+v^2 ≤ (1/2:ℝ)^2) :
    closedBall (0:Space) w ⊆ hull (model e x y h u v b) := by
  intro z hz
  have size : z 0^2+z 1^2+z 2^2 ≤ w^2 := by
    have g := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) 2
    rw [dist_zero_right,←real_inner_self_eq_norm_sq,Shadow9.dot] at g
    linarith only [g]
  let α := max 0 (-(e*z 2))/h
  let β := max 0 (e*z 2)/b
  obtain ⟨la,lb,k,s0⟩ := weight (z:=z 2) (α:=α) (β:=β) sgn pos ph pb
    (by linarith only [size,sq_nonneg (z 0),sq_nonneg (z 1)]) rfl rfl
  let m := z 0-α*x-β*u
  let n := z 1-α*y-β*v
  let d0 := 1-α-β
  have form (a j : ℝ) (norm : a^2+j^2 ≤ 2^2) : a*m+j*n ≤ d0 := by
    have main := cauchy pos.le (by norm_num) (u:=z 0) (v:=z 1)
      (by linarith only [size,sq_nonneg (z 2)]) norm
    have rev : (-a)^2+(-j)^2 ≤ 2^2 := by simpa only [neg_sq] using norm
    have c0 := cauchy (by norm_num) (by norm_num) rad rev
    have c1 := cauchy (by norm_num) (by norm_num) off rev
    unfold m n d0
    linarith only [main,mul_le_mul_of_nonneg_left c0 la,
      mul_le_mul_of_nonneg_left c1 lb,k,small]
  let l : Vertex → ℝ := ![(d0-n-T*m)/3,(d0-n+T*m)/3,(d0+2*n)/3,α,β]
  have one : ∑ i, l i = 1 := by norm_num [Fin.sum_univ_five,l,d0];ring
  have nn : ∀ i ∈ Finset.univ, 0 ≤ l i := by
    intro i _
    fin_cases i <;> norm_num [l]
    · linarith only [form T 1 (by linarith only [t_sq])]
    · linarith only [form (-T) 1 (by linarith only [t_sq])]
    · linarith only [form 0 (-2) (by norm_num)]
    · exact la
    exact lb
  have id : ∑ i, l i • model e x y h u v b i = z := by
    ext j
    fin_cases j <;> norm_num [Fin.sum_univ_five,l,model,A,B,C]
    · unfold m;linear_combination ((z 0-α*x-β*u)/3)*t_sq
    · unfold n;ring
    linarith only [s0]
  rw [←id]
  exact (convex_convexHull ℝ _).sum_mem nn one fun i _ => subset_convexHull _ _ (Set.mem_range_self i)

theorem stable (sgn : e^2=1) (pos : 0 < w) (small : w ≤ 1/4)
    (ph : 4*w ≤ h) (pb : 4*w ≤ b)
    (r0 : 0≤r) (r1 : r≤1/2) (rad : x^2+y^2=r^2)
    (t0 : 0≤t) (t1 : t≤1/2) (off : u^2+v^2 ≤ t^2)
    (h1 : h ≤ 1.0595*(1+r))
    (b1 : 2*t+0.242*b ≤ 1) (b2 : 1.918*t+0.6186*b ≤ 1.089)
    {Q : Solid} (near : dist Q (model e x y h u v b) ≤ w/1000000) :
    Meter.Full Q ∧ 1.0072239 ≤ number (hull Q) ∧ passes (hull Q) Origin.scale := by
  obtain ⟨f,k,_⟩ := asymmetric sgn (by linarith : 0<h) (by linarith : 0≤b)
    r0 r1 rad t0 t1 off h1 b1 b2
  have m := ball sgn pos small ph pb (rad.le.trans (pow_le_pow_left₀ r0 r1 2))
    (off.trans (pow_le_pow_left₀ t0 t1 2))
  have cl : dist Q (model e x y h u v b) < 0.00000101*w := by linarith
  obtain ⟨g,j⟩ := Bracket.persist (by norm_num : (0:ℝ)<0.00000101) (by norm_num)
    (ball_subset_closedBall.trans m) cl
  have fq := Bracket.inflate (by norm_num : (0:ℝ)<1-0.00000101) f g
  have pass := Bracket.nested f (by norm_num) (by norm_num) g j
    (by norm_num : (0:ℝ)<1.0072239) (by linarith)
  have val : 1.0072239 ≤ number (hull Q) := le_csSup (bdd fq) pass
  exact ⟨fq,val,Uniform.passes_below fq (by linarith only [Origin.scale_interval.1])
    (by linarith only [val,Origin.scale_interval.2])⟩
#print axioms stable
end Five.Ana12
