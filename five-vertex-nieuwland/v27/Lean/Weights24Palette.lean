import Weights24Exact
/-! Every optimizer places the first vertex at a weight in a shrinking
open interval. Even levels rescaled by the mass cannot form one fixed
finite list that attains all the optima. -/
noncomputable section
namespace Five.Weights24
open Tetra FourVertex Real
set_option maxHeartbeats 6600000
set_option maxRecDepth 27000
variable {t l u v : ℝ} {w : Vertex → ℝ}

def endpoint : ℝ := 73/224

theorem narrow (p : 0<t) (h : t≤1) (g : Fits t (best t) l u v w) :
    endpoint-t < w 0 ∧ w 0 < endpoint*l := by
  obtain ⟨r,m,n,_,_⟩ := pinned p g
  have f : Site t l (moveX t) (moveY t) (w 0) := by
    simpa [X,Y,m,n] using g.all 0
  have lim := (contracted p h).2
  have z : 1-l≤t/20 := by rw [r];unfold mass;linarith only [lim]
  obtain ⟨a,_,b⟩ := bounds p h
  obtain ⟨i,j,_⟩ := f.bounds p
  have k : 25/24-t<best t := by
    linarith only [equation p,mul_le_mul_of_nonneg_right b p.le,p]
  constructor
  · unfold endpoint
    unfold moveX at j
    linarith only [j,k,z,p]
  have w0 : w 0≤1/3 := by
    unfold moveX at i
    linarith only [i,b]
  have y0 : 2*t/3≤moveY t-t*w 0 := by
    unfold moveY
    linarith only [mul_le_mul_of_nonneg_right w0 p.le,mul_lt_mul_of_pos_right a p]
  have low : 2*t/5≤moveX t-140*w 0 := by
    linarith only [f.left,y0,p,mul_le_mul_of_nonneg_right h i]
  have top : moveX t-140*(endpoint*l) < 2*t/5 := by
    have y := rightX p
    rw [←r] at y
    unfold endpoint moveX
    unfold moveX at y
    linarith only [y,z,p,lim,mul_lt_mul_of_pos_right a p]
  linarith only [top,low]

private lemma avoid (S : Finset ℝ) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ ∀ z∈S, z≤endpoint-t ∨ endpoint≤z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨d,p,h,j⟩ := ih
    by_cases e : a<endpoint
    · refine ⟨min d (endpoint-a),lt_min p (sub_pos.mpr e),
        (min_le_left _ _).trans h,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | m
      · left;linarith only [min_le_right d (endpoint-z)]
      rcases j _ m with l|r
      · left;linarith only [l,min_le_left d (endpoint-a)]
      exact .inr r
    refine ⟨d,p,h,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | m
    · exact .inr (le_of_not_gt e)
    exact j _ m

theorem no_palette (S : Finset ℝ) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ ∀ l u v w, Fits t (best t) l u v w →
      w 0 ∉ S ∧ ∀ z∈S, w 0≠l*z := by
  obtain ⟨t,p,h,skip⟩ := avoid S
  refine ⟨t,p,h,?_⟩
  intro l u v w g
  obtain ⟨a,b⟩ := narrow p h g
  have c : w 0<endpoint := b.trans_le (by
    simpa using mul_le_mul_of_nonneg_left g.high (show 0≤endpoint by unfold endpoint;norm_num))
  have d : 0<l := by
    by_contra! k
    have m := mul_nonpos_of_nonneg_of_nonpos (show 0≤endpoint by unfold endpoint;norm_num) k
    linarith only [(g.all 0).low,m,b]
  constructor
  · intro m
    exact (skip _ m).elim (not_le.mpr a) (not_le.mpr c)
  intro z e eq
  have zn : 0≤z := nonneg_of_mul_nonneg_right (eq ▸ (g.all 0).low) d
  rcases skip _ e with y|y
  · linarith only [eq,a,y,mul_le_mul_of_nonneg_right g.high zn]
  linarith only [eq,b,mul_le_mul_of_nonneg_left y d.le]

#print axioms narrow
#print axioms no_palette
end Five.Weights24
