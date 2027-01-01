import Offset14Test
noncomputable section
namespace Five.Offset14
open Tetra FourVertex Box7 Metric
open Ana12 (model)
set_option maxHeartbeats 6600000
set_option maxRecDepth 32000

variable {x y h u v b : ℝ} {Q : Solid}

theorem stable (l : 1.095 ≤ h) (p : h ≤ 1.1177) (k : 1.095 ≤ b) (q : b ≤ 1.1177)
    (rad : x^2+y^2 ≤ 0.18^2) (oth : u^2+v^2 ≤ 0.18^2)
    (d : |h-b| ≤ 0.04*big x y u v)
    (noncentral : 0.00002 ≤ big x y u v)
    (cl : dist Q (model 1 x y h u v b) ≤ 0.0000000017) :
    Origin.scale < number (hull Q) := by
  by_contra! bad
  let a := big x y u v
  have eq : a^2=max (x^2+y^2) (u^2+v^2) := Real.sq_sqrt (by positivity)
  have small := Ana12.central (by norm_num : (1:ℝ)^2=1) (h:=h) (b:=b)
    ⟨by linarith,p⟩ ⟨by linarith,q⟩ rad oth (Q:=Q) (by linarith only [cl]) bad
  have hi : a ≤ 0.055 := le_of_sq_le_sq (eq.trans_le (max_le small.1.le small.2.le)) (by norm_num)
  have pa : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.00002) noncentral
  let P := model 1 x y h u v b
  have pass : s ≤ number (hull P) := by
    rcases le_total (u^2+v^2) (x^2+y^2) with t|t
    · rw [max_eq_left t] at eq
      exact directional (by norm_num : (1:ℝ)^2=1) pa hi eq.symm (t.trans_eq eq.symm) l
        (by linarith) (by unfold a;linarith only [abs_le.mp d]) (by linarith) (.inr (.inl ⟨by linarith,noncentral⟩))
    rw [max_eq_right t] at eq
    let σ := Equiv.swap (3:Vertex) 4
    have e : model (-1) u v b x y h = P ∘ σ := by
      funext i;fin_cases i <;> norm_num [P,model,σ,Equiv.swap_apply_def]
    have m := directional (b:=h) (by norm_num : (-1:ℝ)^2=1) pa hi eq.symm (t.trans_eq eq.symm) k
      (by linarith) (by unfold a;linarith only [abs_le.mp d]) (by linarith) (.inr (.inl ⟨by linarith,noncentral⟩))
    rwa [e,Meter.reindex] at m
  have f : Meter.Full P := Ana12.full (by norm_num : (1:ℝ)^2=1) (by linarith : 0<h)
  have m : closedBall (0:Space) (1/4) ⊆ hull P :=
    Ana12.ball (by norm_num) (by norm_num) (by norm_num) (by linarith only [l]) (by linarith only [k])
        (by linarith only [rad]) (by linarith only [oth])
  have dist0 : dist Q P < 0.000000007*(1/4) := by unfold P;linarith only [cl]
  obtain ⟨g,j⟩ := Bracket.persist (by norm_num : (0:ℝ)<0.000000007) (by norm_num)
    (ball_subset_closedBall.trans m) dist0
  have fq := Bracket.inflate (by norm_num : (0:ℝ)<1-0.000000007) f g
  unfold s at pass
  have h0 := Bracket.nested f (by norm_num) (by norm_num) g j
    (by norm_num : (0:ℝ)<1.0072238255) (by linarith only [pass])
  have val : 1.0072238255 ≤ number (hull Q) := le_csSup (bdd fq) h0
  linarith only [val,bad,Origin.scale_interval.2]

#print axioms stable
end Five.Offset14
