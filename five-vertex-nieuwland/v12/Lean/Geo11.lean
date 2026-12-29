import Geo11Frames
/-! The transverse radius bound also holds when longitudinal coordinates
coincide. Only the longitudinal coordinates need perturbation. -/
noncomputable section
namespace Five.Geo11
open Tetra FourVertex Rod Set
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def target : Data := ![0,1,1/4,1/2,3/4]
def drift (X : Data) (t : ℝ) : Data := fun i => (1-t)*X i + t*target i
lemma regular_target : Function.Injective target := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [target]

lemma move_cont (X Y Z : Data) : Continuous (fun t => Flat.geom (drift X t) Y Z) := by
  apply continuous_pi;intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f:=fun t : ℝ => ![drift X t i,Y i,Z i])
  apply continuous_pi;intro j;fin_cases j <;> simp [drift] <;> fun_prop

theorem criterion (X Y Z : Data) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (s : ℝ) (ps : 0 < s) (sm : s*(0.975+2*Y 2) ≤ 1)
    (disk : ∀ i, Y i^2+Z i^2 ≤ Y 2^2)
    (full : Meter.Full (Flat.geom X Y Z)) :
    s ≤ number (hull (Flat.geom X Y Z)) := by
  by_contra! bad
  let G := {t : ℝ | Meter.Full (Flat.geom (drift X t) Y Z) ∧
    number (hull (Flat.geom (drift X t) Y Z)) < s}
  let S := {t : ℝ | ∀ i j, X i≠X j → drift X t i ≠ drift X t j}
  have og : IsOpen G := (Bracket.below_open (s:=s)).preimage (move_cont X Y Z)
  have os : IsOpen S := by
    simp only [S,Set.ofPred_forall]
    apply isOpen_iInter_of_finite;intro i
    apply isOpen_iInter_of_finite;intro j
    apply isOpen_iInter_of_finite;intro _
    exact isOpen_ne_fun (by unfold drift;fun_prop) (by unfold drift;fun_prop)
  have d0 : drift X 0 = X := by ext; simp [drift]
  have m : 0 ∈ G ∩ S ∩ Set.Iio 1 :=
    ⟨⟨by change Meter.Full _ ∧ _;rw [d0];exact ⟨full,bad⟩,
      by intro i j h;rw [d0];exact h⟩,by norm_num⟩
  obtain ⟨r,p,v⟩ := Metric.isOpen_iff.mp ((og.inter os).inter isOpen_Iio) _ m
  have pt : 0 < r/2 := by positivity
  obtain ⟨⟨⟨f,k⟩,e⟩,h⟩ := v (show r/2 ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos pt];linarith)
  have inj : Function.Injective (drift X (r/2)) := by
    intro i j w
    have q : X i=X j := by_contra fun a => (e _ _ a) w
    apply regular_target
    simp only [drift,q,add_right_inj] at w
    exact mul_left_cancel₀ pt.ne' w
  have box (i) : 0 ≤ drift X (r/2) i ∧ drift X (r/2) i ≤ 1 := by
    have b : 0 ≤ target i ∧ target i ≤ 1 := by fin_cases i <;> norm_num [target]
    have c : 0 ≤ 1-r/2 := sub_nonneg.mpr (le_of_lt h)
    unfold drift
    exact ⟨add_nonneg (mul_nonneg c (l i)) (mul_nonneg pt.le b.1),
      by linarith only [mul_le_mul_of_nonneg_left (u i) c,mul_le_mul_of_nonneg_left b.2 pt.le]⟩
  apply k.not_ge
  exact injective _ Y Z inj (by simp [drift,target,x0]) (by simp [drift,target,x1]) y0 y1 z0 z1
    hy (fun i => (box i).1) (fun i => (box i).2) s ps sm disk f

theorem bound (X Y Z : Data) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (disk : ∀ i, Y i^2+Z i^2 ≤ Y 2^2) (full : Meter.Full (Flat.geom X Y Z)) :
    1 / (0.975+2*Y 2) ≤ number (hull (Flat.geom X Y Z)) := by
  have p : 0 < 0.975+2*Y 2 := by positivity
  exact criterion X Y Z x0 x1 y0 y1 z0 z1 hy l u _ (by positivity)
    (by rw [div_mul_cancel₀ _ p.ne']) disk full

theorem normalized {x : Cells.E} (m : Zone.Reduced x) :
    1 / (0.975+2*x 1) ≤ number (hull (Cells.geom x)) := by
  have f := Box7.genuine m.1
  rw [Cells.geom_eq] at f ⊢
  obtain ⟨_,a,h,b,c,_,_,u,v⟩ := m
  refine bound _ _ _ rfl rfl rfl rfl rfl rfl (by change 0 < x 1;linarith) ?_ ?_ ?_ f
  · intro i;fin_cases i <;> norm_num [Cells.ix,Cells.data] <;> linarith
  · intro i;fin_cases i <;> norm_num [Cells.ix,Cells.data] <;> linarith
  intro i;fin_cases i <;> norm_num [Cells.ix,Cells.data] <;> first | positivity | exact u | exact v

theorem exclude {x : Cells.E} (m : Zone.Reduced x) (h : x 1 ≤ 0.0089139) :
    1.007224 ≤ number (hull (Cells.geom x)) ∧ passes (hull (Cells.geom x)) Origin.scale := by
  have p : 0 < 0.975+2*x 1 := by linarith only [m.2.2.1.1]
  have k : 1.007224 ≤ number (hull (Cells.geom x)) :=
    le_trans ((le_div_iff₀ p).mpr (by linarith only [h])) (normalized m)
  exact ⟨k,Uniform.passes_below (Box7.genuine m.1) (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩

#print axioms criterion
#print axioms bound
#print axioms normalized
#print axioms exclude
end Five.Geo11
