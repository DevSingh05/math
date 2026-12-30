import Core16Map
/-! The horizontal map (x,y) ↦ (1−x−ky,y) exchanges the ends of
the unit edge and fixes the third vertex when kh=1−2a.
Its largest singular value gives the attained scale in these views. -/
noncomputable section
namespace Five.Core16
open Tetra Tetra.Expansion FourVertex Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

def rate (k : ℝ) := (√(4+k^2)+k)/2
def rise (k : ℝ) := √(k*rate k)
def run (k : ℝ) := rise k/rate k

variable {a h x y u p q v s k l d e t : ℝ}

lemma rate_sq (k : ℝ) : rate k^2=1+k*rate k := by
  unfold rate
  linarith only [sq_sqrt (by positivity : 0≤4+k^2)]

lemma rate_one (pk : 0≤k) : 1≤rate k := by
  have b : 2≤√(4+k^2) := le_sqrt_of_sq_le (by linarith only [sq_nonneg k])
  unfold rate;linarith

lemma rate_pos (pk : 0≤k) : 0<rate k := lt_of_lt_of_le zero_lt_one (rate_one pk)

lemma order (pk : 0≤k) (ps : 0<s) : s ≤ rate k ↔ s^2 ≤ 1+k*s := by
  have b := rate_pos pk
  have z : 0<rate k-k := by
    apply pos_of_mul_pos_left _ b.le
    linarith only [rate_sq k]
  have k1 : 0<rate k-k+s := add_pos z ps
  constructor
  · intro w
    linarith only [mul_nonneg (sub_nonneg.mpr w) k1.le,rate_sq k]
  intro w
  by_contra! bad
  linarith only [mul_pos (sub_pos.mpr bad) k1,rate_sq k,w]

lemma threshold (lo : 0.014397≤k) : 1.007224≤rate k :=
  (order (by linarith) (by norm_num)).mpr (by linarith only [lo])

lemma rates (pk : 0≤k) : Lens (rate k) k 1 (run k) (rise k) := by
  have p := rate_pos pk
  have e : rise k^2=k*rate k := sq_sqrt (by positivity)
  have g := rate_sq k
  have d : run k*rise k=k := by
    rw [run,div_mul_eq_mul_div,←sq,e,mul_div_cancel_right₀ _ p.ne']
  have dx : run k^2+k^2=k*rate k := by
    unfold run
    apply mul_right_cancel₀ (sq_pos_of_pos p).ne'
    rw [add_mul,div_pow,div_mul_cancel₀ _ (sq_pos_of_pos p).ne',e]
    linarith only [congrArg (fun w => k*rate k*w) g]
  exact ⟨p,by linarith only [dx,g],by linarith only [e,g],by simpa only [mul_one]⟩

def Fits (k x y u p q v a h : ℝ) :=
  ∃ t : ℝ, t^2=1 ∧ Inside a h k 1 (run k) (rise k) x y (t*(-u)) ∧
     Inside a h k 1 (run k) (rise k) p q (t*v)

theorem involution (ph : 0<h) (pu : 0<u) (pk : 0≤k) (fix : k*h=1-2*a)
    (r : Fits k x y u p q v a h) :
    rate k ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨t,g,b,c⟩ := r
  apply test (rates pk) ph pu g _ b c
  unfold Inside
  dsimp only
  rw [fix];split_ands <;> linarith only [ph]
#print axioms threshold
#print axioms involution
end Five.Core16
