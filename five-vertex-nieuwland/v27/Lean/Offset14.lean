import Offset14Near
/-! A six-parameter family of centered-equator models.
The two displacements have unrelated magnitudes and directions. -/
noncomputable section
namespace Five.Offset14
open Tetra FourVertex Box7
open Ana12 (model)
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

variable {x y h u v b a : ℝ}
def gap (a h b : ℝ) :=
  |h-b| ≤ 0.04*a ∨ (1.11759 ≤ h ∧ h ≤ 1.11763 ∧ 1.11759 ≤ b ∧ b ≤ 1.11763 ∧ |h-b| ≤ 0.0000056)

theorem ordered (l : 1.095 ≤ h) (p : h ≤ 1.1177) (k : 1.095 ≤ b) (q : b ≤ 1.1177)
    (pa : 0≤a) (sa : a≤0.18) (rad : x^2+y^2=a^2) (oth : u^2+v^2≤a^2)
    (d : gap a h b) :
    rigid (model 1 x y h u v b) := by
  rcases pa.eq_or_lt with t|t
  · have j : x=0 ∧ y=0 ∧ u=0 ∧ v=0 := by
      rw [←t] at rad oth
      split_ands <;> nlinarith only [rad,oth,sq_nonneg x,sq_nonneg y,sq_nonneg u,sq_nonneg v]
    rw [j.1,j.2.1,j.2.2.1,j.2.2.2]
    exact Shape13.all h b (by linarith) (by linarith)
  by_cases z : a ≤ 0.055
  · have cl : h-0.04*a ≤ b ∨ (localSize a h ∧ localSize a b) := by
      rcases d with d|⟨i,j,r,s,o⟩
      · left;linarith only [abs_le.mp d]
      by_cases big : 0.00014≤a
      · left;linarith only [big,abs_le.mp o]
      exact Or.inr ⟨.inr ⟨le_of_not_ge big,i,j⟩,.inr ⟨le_of_not_ge big,r,s⟩⟩
    rcases cl with g|⟨i,j⟩
    · by_cases sz : Room a h
      · have m := directional (by norm_num : (1:ℝ)^2=1) t z rad oth l (by linarith) g (by linarith) sz
        apply Shape13.trivial_rigid
        unfold s at m;linarith only [m,Origin.scale_interval.2]
      unfold Room at sz
      push Not at sz
      have s : a≤0.00002 := (sz.2.1 (by linarith)).le
      exact near pa (.inl ⟨s,by linarith [sz.1],p⟩) (.inl ⟨s,by linarith [sz.1],q⟩) rad.le oth
    exact near pa i j rad.le oth
  apply Shape13.trivial_rigid
  by_contra! w
  have m := Ana12.central (by norm_num : (1:ℝ)^2=1) (h:=h) (b:=b)
    ⟨by linarith,p⟩ ⟨by linarith,q⟩ (rad.trans_le (pow_le_pow_left₀ pa sa 2))
    (oth.trans (pow_le_pow_left₀ pa sa 2)) (by simp;norm_num) w
  exact z (le_of_sq_le_sq (rad.symm.trans_le m.1.le) (by norm_num))

def big (x y u v : ℝ) := Real.sqrt (max (x^2+y^2) (u^2+v^2))

theorem all (l : 1.095 ≤ h) (p : h ≤ 1.1177) (k : 1.095 ≤ b) (q : b ≤ 1.1177)
    (rad : x^2+y^2 ≤ 0.18^2) (oth : u^2+v^2 ≤ 0.18^2)
    (d : gap (big x y u v) h b) :
    Origin.scale ≤ number (hull (model 1 x y h u v b)) ∧
      (number (hull (model 1 x y h u v b)) ≤ Origin.scale →
        Passage5.SameShape (model 1 x y h u v b)) := by
  let a := big x y u v
  have eq : a^2=max (x^2+y^2) (u^2+v^2) := Real.sq_sqrt (by positivity)
  have hi : a≤0.18 := le_of_sq_le_sq (eq.trans_le (max_le rad oth)) (by norm_num)
  have pa : 0≤a := Real.sqrt_nonneg _
  rcases le_total (u^2+v^2) (x^2+y^2) with t|t
  · rw [max_eq_left t] at eq
    exact ordered l p k q pa hi eq.symm (t.trans_eq eq.symm) d
  rw [max_eq_right t] at eq
  have dd : gap a b h := by
    rcases d with g|⟨i,j,o,w,g⟩
    · left;rw [abs_sub_comm];exact g
    right;exact ⟨o,w,i,j,by rw [abs_sub_comm];exact g⟩
  have m := ordered k q l p pa hi eq.symm (t.trans_eq eq.symm) dd
  let σ := Equiv.swap (3:Vertex) 4
  let P := model 1 x y h u v b
  have e : model 1 u v b x y h = fun i => Zone.flipZ (P (σ i)) := by
    funext i; rw [Zone.flipZ_at]
    fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [σ,Equiv.swap_apply_def,P,model,Ana12.A,Ana12.B,Ana12.C]
  have same : number (hull (model 1 u v b x y h)) = number (hull P) := by
    have r := Move.rebase Zone.flipZ (by norm_num : (1:ℝ) ≠ 0) (P ∘ σ)
    rw [Meter.reindex] at r
    rw [e]
    simpa [Function.comp_apply] using r
  refine ⟨m.1.trans_eq same,fun x => ?_⟩
  have t := m.2 (same.trans_le x)
  rw [e] at t
  apply Box7.pull _ 1 one_pos Zone.flipZ σ
  simpa using t

theorem neighborhood (l : 1.117609 ≤ h ∧ h ≤ 1.117614)
    (k : 1.117609 ≤ b ∧ b ≤ 1.117614)
    (rad : x^2+y^2 ≤ 0.18^2) (oth : u^2+v^2 ≤ 0.18^2) :
    rigid (model 1 x y h u v b) := by
  apply all (by linarith only [l]) (by linarith only [l]) (by linarith only [k]) (by linarith only [k]) rad oth
  right
  rw [abs_le]
  split_ands <;> linarith only [l,k]
#print axioms ordered
#print axioms all
#print axioms neighborhood
end Five.Offset14
