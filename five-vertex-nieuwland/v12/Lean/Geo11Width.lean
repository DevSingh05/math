import Geo11
/-! Charge the measured transverse diameter in place of twice
the maximum transverse radius. -/
noncomputable section
namespace Five.Geo11
open Tetra Tetra.Expansion FourVertex Rod Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def Diameter (Y Z : Data) (w : ℝ) : Prop :=
  ∀ i j, (Y i-Y j)^2+(Z i-Z j)^2 ≤ w^2

lemma width (X Y Z : Data) (p q w : ℝ) (pw : 0<w)
    (disk : Diameter Y Z w) (unit0 : p^2+q^2=1) :
    ∀ i j, ⟪C p q,Flat.geom X Y Z i⟫-⟪C p q,Flat.geom X Y Z j⟫ ≤ 2*(w/2) := by
  intro i j
  simp only [C,Flat.geom,Five.triple]
  apply le_of_sq_le_sq _ (by positivity)
  have e := congrArg (fun t : ℝ => t*((Y i-Y j)^2+(Z i-Z j)^2)) unit0
  linarith only [e,disk i j,sq_nonneg (p*(Y i-Y j)+q*(Z i-Z j))]

theorem byWidth (X Y Z : Data) (w : ℝ) (pw : 0<w) (inj : Function.Injective X) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (s : ℝ) (ps : 0 < s) (sm : s*(0.975+2*(w/2)) ≤ 1)
    (disk : Diameter Y Z w)
    (full : (interior (hull (Flat.geom X Y Z))).Nonempty) :
    s ≤ number (hull (Flat.geom X Y Z)) := by
  obtain ⟨c,d,D,i,j,k,t,vv,p,g,q,a⟩ := profile (Z:=Z) inj x0 x1 y0 y1 hy l u
  obtain ⟨m,f⟩ := tilt a (by linarith)
  obtain ⟨b,r,w⟩ := shadow_height X Y Z p g q
  let b0 := H (res Y i j k t) (res Z i j k t) D
  have u := corner (P:=Flat.geom X Y Z) (a:=A) (b:=b0) 0
  have v := corner (P:=Flat.geom X Y Z) (a:=A) (b:=b0) 1
  have g : shot A b0 (Flat.geom X Y Z 0) = (0,0) := by
    simp [shot,A,H,b0,Flat.geom,Five.triple,x0,y0,z0]
  have k1 : shot A b0 (Flat.geom X Y Z 1) = (1,0) := by
    simp only [shot,A,H,b0,Flat.geom,Five.triple,x1,y1,z1];norm_num
  rw [g] at u;rw [k1] at v
  exact lower full ps (from_widths _ _ _ _ _ _ _ _ _ _
    (host p q) (plug c d m vv) u v r w p (half_pos pw) ps sm (width X Y Z c d _ pw disk vv) (width2 X Y Z c d p f))

theorem useWidth (X Y Z : Data) (w : ℝ) (pw : 0<w) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (s : ℝ) (ps : 0 < s) (sm : s*(0.975+2*(w/2)) ≤ 1)
    (disk : Diameter Y Z w)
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
  exact byWidth _ Y Z w pw inj (by simp [drift,target,x0]) (by simp [drift,target,x1]) y0 y1 z0 z1
    hy (fun i => (box i).1) (fun i => (box i).2) s ps sm disk f

theorem transverse (X Y Z : Data) (w : ℝ) (pw : 0<w) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (disk : Diameter Y Z w) (full : Meter.Full (Flat.geom X Y Z)) :
    1 / (0.975+w) ≤ number (hull (Flat.geom X Y Z)) := by
  have p : 0 < 0.975+w := by positivity
  exact useWidth X Y Z w pw x0 x1 y0 y1 z0 z1 hy l u _ (by positivity)
    (by rw [mul_div_cancel₀ w (by norm_num : (2:ℝ)≠0),div_mul_cancel₀ _ p.ne']) disk full

def thinDisk (x : Cells.E) := Diameter (Cells.ix x 1) (Cells.ix x 2) 0.0178278

theorem exceeds {x : Cells.E} (m : Zone.Reduced x) (h : thinDisk x) :
    1.007224 ≤ number (hull (Cells.geom x)) ∧ passes (hull (Cells.geom x)) Origin.scale := by
  have f := Box7.genuine m.1
  have k : 1.007224 ≤ number (hull (Cells.geom x)) := by
    rw [Cells.geom_eq] at f ⊢
    obtain ⟨_,a,r,b,c,_⟩ := m
    refine le_trans (by norm_num : (1.007224:ℝ) ≤ 1/(0.975+0.0178278))
      (transverse _ _ _ _ (by norm_num) rfl rfl rfl rfl rfl rfl
        (by change 0 < x 1;linarith) ?_ ?_ h f)
    · intro i;fin_cases i <;> norm_num [Cells.ix,Cells.data] <;> linarith
    · intro i;fin_cases i <;> norm_num [Cells.ix,Cells.data] <;> linarith
  exact ⟨k,Uniform.passes_below f (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩

theorem grid {x : Cells.E} {q : Box7.Pack.Node} (m : Atlas.Core x) (d : Atlas.close x q)
    (h : q 1 ≤ 8913899999) : 1.007224 ≤ number (hull (Cells.geom x)) ∧
      passes (hull (Cells.geom x)) Origin.scale := by
  have a : (q 1:ℝ) ≤ 8913899999 := by exact_mod_cast h
  exact exclude m.1 (by linarith only [a,(abs_lt.mp (Atlas.error d 1)).1])

theorem tube {x : Cells.E} (m : Zone.Reduced x) (h : x 1 ≤ 0.0088764) :
    1.0073 ≤ number (hull (Cells.geom x)) := by
  have p : 0 < 0.975+2*x 1 := by linarith only [m.2.2.1.1]
  exact le_trans ((le_div_iff₀ p).mpr (by linarith only [h])) (normalized m)

#print axioms tube
#print axioms grid
#print axioms transverse
#print axioms exceeds
end Five.Geo11
