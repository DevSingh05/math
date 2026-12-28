import SpikeSample
import SpikeObstacle
noncomputable section
namespace Tetra.Spike
open Matrix Tetra.Sparse Obstacle
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

def asMat (A : Six ℝ) : S3 :=
  Matrix.of ![![A.x,A.w,A.v],![A.w,A.y,A.u],![A.v,A.u,A.z]]
theorem symmetric (A : Six ℝ) : (asMat A)ᵀ=asMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem criterion_mat (A : Six ℝ)
    (h : 0 ≤ (forms A).z ∨ 0 ≤ (forms A).x ∧ 0 ≤ (forms A).y) :
    0 ≤ (asMat A).det ∨
      ((asMat A) 0 0+(asMat A) 1 1+(asMat A) 2 2 ≤ 0 ∧ 0 ≤ sigma (asMat A)) := by
  rcases h with h | ⟨h1,h2⟩
  · left
    rw [det_fin_three]
    simp [asMat,forms] at h ⊢
    linarith only [h]
  · right
    simp [asMat,forms,sigma] at h1 h2 ⊢
    constructor <;> linarith only [h1,h2]

def mix3 (x y z : ℝ) (A : Net ℝ) : Tri ℝ :=
  ⟨x*A.x.x+y*A.y.x+z*A.z.x,x*A.x.y+y*A.y.y+z*A.z.y,x*A.x.z+y*A.y.z+z*A.z.z⟩

def Qmetric (m : ℝ) (p : Tri ℝ) :=
  (6-2*m)*(p.x^2+p.y^2+p.z^2)+(m-2)*(p.x+p.y+p.z)^2

theorem expansion (m : ℝ) (A : Net ℝ) (x y z : ℝ) :
    B (asMat (realData m A)) ![x,y,z] ![x,y,z] =
    (4-m)*Qmetric m (mix3 x y z A) - 64*Qmetric m ⟨x,y,z⟩ := by
  simp [B,asMat,dotProduct,mulVec,Fin.sum_univ_three,realData,entry,form,dot3,sum3,Qmetric,mix3]
  ring

theorem image (W : I → Row) (hw : stochastic W) (z : Row) (i : I) :
    (z 0-z 3)*(4*W i 0-4*W 3 0) +
    (z 1-z 3)*(4*W i 1-4*W 3 1) +
    (z 2-z 3)*(4*W i 2-4*W 3 2) =
      4*(mv W z i - mv W z 3) := by
  have hi := (hw i).2
  have h3 := (hw 3).2
  simp only [mv,Fin.sum_univ_four] at hi h3 ⊢
  linarith only [congrArg (fun t => t*z 3) hi,congrArg (fun t => t*z 3) h3]

def baseDiff (z : Row) : Tri ℝ := ⟨z 0-z 3,z 1-z 3,z 2-z 3⟩

theorem mix3_image (W : I → Row) (hw : stochastic W) (z : Row) :
    mix3 (z 0-z 3) (z 1-z 3) (z 2-z 3) (scaled W) =
      Tri.fmap (fun x => 4*x) (baseDiff (mv W z)) := by
  simp only [mix3,scaled,columns,col,Tri.fmap,baseDiff,Tri.mk.injEq]
  exact ⟨image W hw z 0,image W hw z 1,image W hw z 2⟩

theorem F_metric {m : ℝ} (hr : Root m) (z : Row) :
    Qmetric m (baseDiff z) = (6-2*m)*F m z := by
  unfold Qmetric baseDiff F
  have h : (6-2*m) ≠ 0 := hr.metric_pos.ne'
  dsimp only
  symm
  rw [mul_add, ← mul_assoc (6-2*m) ((m-2)/(6-2*m)), mul_div_cancel₀ _ h]

theorem scale_four (m : ℝ) (p : Tri ℝ) :
    Qmetric m (Tri.fmap (fun x => 4*x) p) = 16*Qmetric m p := by
  simp only [Qmetric,Tri.fmap]; ring

theorem residual_eq {m : ℝ} (r : Root m) (W : I → Row) (hw : stochastic W) (z : Row) :
    (16*(4-m)*(6-2*m))*(F m (mv W z)-4/(4-m)*F m z) =
    B (asMat (residual m W)) (dif z) (dif z) := by
  unfold dif residual
  rw [expansion,mix3_image W hw,scale_four,F_metric r]
  change _ = _ - 64*Qmetric m (baseDiff z)
  rw [F_metric r]
  have k := mul_div_cancel₀ (4:ℝ) r.den_pos.ne'
  linear_combination -16*(6-2*m)*F m z*k

theorem ordinary {m : ℝ} (r : Root m) (t : Pattern) (ht : t ∈ regularList ++ splitList)
    (d : degreeOK m t) (x y : ℝ) (hx : unit x) (hy : unit y)
    (hw : stochastic (chart t x y)) (u v : Row) : ¬ Spike.grows m (chart t x y) u v := by
  have pass := sign_transfer r t ht d x y hx hy
  have h := criterion_mat (residual m (chart t x y)) pass
  have h1 := r.den_pos
  have h2 := r.metric_pos
  exact obstruct r _ hw u v _ (symmetric _) h (16*(4-m)*(6-2*m)) (by positivity) (residual_eq r _ hw)

#print axioms ordinary
end Tetra.Spike
