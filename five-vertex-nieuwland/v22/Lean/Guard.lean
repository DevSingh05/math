import Passage20
/-! A finite vertex perturbation estimate with an explicit remaining margin.
Plane has the product norm, so the closed buffers are squares. -/
noncomputable section
namespace Five.Halo
open Tetra FourVertex Tetra.Expansion Real Metric
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 35000

lemma support {f : Open.Dual} (h : ‖f‖=1) {r R : ℝ} (p : 0<R) (gap : r<R) :
    ∃ e : Plane, ‖e‖≤R ∧ r<f e := by
  obtain ⟨x,k,z⟩ := f.exists_lt_apply_of_lt_opNorm
    (show r/R<‖f‖ by rw [h];exact (div_lt_one p).mpr gap)
  have b : ‖R • x‖≤R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact (mul_le_mul_of_nonneg_left k.le p.le).trans_eq (mul_one R)
  have a : r < |f (R • x)| := by
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos p,mul_comm,←Real.norm_eq_abs]
    exact (div_lt_iff₀ p).mp z
  rcases lt_abs.mp a with t|t
  · exact ⟨_,b,t⟩
  exact ⟨-(R • x),by rw [norm_neg];exact b,by rw [map_neg];linarith only [t]⟩

lemma panel_buffer {V W : Open.Panel} {x y : Plane} {A B R : ℝ}
    (a : 0≤A) (b : 0≤B) (gap : A+B<R) (move : ‖y-x‖≤B)
    (near : ∀ j, ‖W j-V j‖≤A) (safe : ∀ e : Plane, ‖e‖≤R →
      x+e ∈ convexHull ℝ (Set.range V)) : Open.positive W y := by
  intro f hf
  rw [mem_sphere,dist_zero_right] at hf
  obtain ⟨e,hE,t⟩ := support hf ((add_nonneg a b).trans_lt gap) gap
  by_contra! out
  have loss (j : Vertex) : f (V j) ≤ f y+A := by
    have k := f.le_opNorm (W j-V j)
    rw [hf,one_mul,map_sub,Real.norm_eq_abs] at k
    linarith only [(abs_le.mp (k.trans (near j))).1,out j]
  have sub : convexHull ℝ (Set.range V) ⊆ {z | f z ≤ f y+A} :=
    convexHull_min (Set.range_subset_iff.mpr loss)
      (convex_halfSpace_le f.toLinearMap.isLinear (f y+A))
  have h : f (x+e)≤f y+A := sub (safe e hE)
  have l := f.le_opNorm (y-x)
  rw [hf,one_mul,map_sub,Real.norm_eq_abs] at l
  rw [map_add] at h
  linarith only [h,t,(abs_le.mp (l.trans move)).2]

lemma project_le {a b : Space} (orth : Ortho2 a b) (x y : Space) :
    ‖shot a b y-shot a b x‖≤‖y-x‖ := by
  have one (u : Space) (k : ⟪u,u⟫=1) : ‖⟪u,y⟫-⟪u,x⟫‖≤‖y-x‖ := by
    rw [←inner_sub_right]
    rw [real_inner_self_eq_norm_sq] at k
    have m : ‖u‖=1 := by nlinarith only [k,norm_nonneg u]
    simpa only [m,one_mul] using norm_inner_le_norm u (y-x)
  rw [Prod.norm_def]
  exact max_le (one a orth.1) (one b orth.2.1)

variable {P Q : Solid} {a b c d : Space} {s ε R : ℝ} {w : Plane}

theorem residual (host : Ortho2 a b) (plug : Ortho2 c d) (ps : 0<s) (pe : 0<ε)
    (near : ∀ i, ‖Q i-P i‖≤ε)
    (safe : ∀ i, ∀ e : Plane, ‖e‖≤R → s • shot c d (P i)+w+e ∈ panel P a b)
    (i : Vertex) (u : Plane) (gap : (1+s)*ε+‖u‖ < R) :
    s • shot c d (Q i)+w+u ∈ interior (panel Q a b) := by
  apply (Open.criterion _ _).mpr
  apply panel_buffer (V:=fun j => shot a b (P j)) (x:=s • shot c d (P i)+w)
    pe.le (show 0≤s*ε+‖u‖ by positivity) (by linarith only [gap] : ε+(s*ε+‖u‖)<R)
    _ (fun j => (project_le host _ _).trans (near j)) (safe i)
  rw [add_sub_right_comm,add_sub_add_right_eq_sub,←smul_sub]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ps]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((project_le plug _ _).trans (near i)) ps.le) _

theorem guard (host : Ortho2 a b) (plug : Ortho2 c d) (ps : 0<s) (pe : 0<ε)
    (gap : (1+s)*ε < R) (near : ∀ i, ‖Q i-P i‖≤ε)
    (safe : ∀ i, ∀ e : Plane, ‖e‖≤R → s • shot c d (P i)+w+e ∈ panel P a b) :
    Add18.fits Q s c d := by
  refine ⟨plug,a,b,w,host,?_⟩
  intro i
  have k := residual host plug ps pe near safe i 0 (by simpa using gap)
  rw [add_zero] at k
  exact interior_subset k
#print axioms residual
#print axioms guard
end Five.Halo
