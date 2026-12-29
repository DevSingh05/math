import Chord12Pass
import Shape12Axes
noncomputable section
namespace Five.Chord12
open Tetra Metric Real FourVertex
open Swivel (Setup G X Y weight norm2)
open scoped RealInnerProductSpace
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000
lemma link_rate {a b m u v : ℝ} (k : 0<a^2+b^2)
    (h : (m/15)^2*(1+(a^2+b^2))*u^2 ≤ (a^2+b^2)*v^2) :
    rate a b m * |u| ≤ |v| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs,rate,norm2,sq_sqrt (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ k]
  linarith only [h]

theorem regularize {P : Solid} {A : Finset Vertex} {g : Space} {m : ℝ}
    (full : Meter.Full P) (s : Setup P A g m) (p : 0<m) (u : m ≤ 1/1000) (few : A.card ≤ 4) :
    ∃ c a b, Regular P A c a b m := by
  obtain ⟨nn,hg,k,f⟩ := s
  obtain ⟨a,b,x,h,t⟩ := Shape12.chooseAxes P A few (g 0) (g 1) m p u
  have back : G (g 0) (g 1) = g := by
    ext i;fin_cases i <;> simp [G,hg]
  rw [back] at x
  obtain ⟨c,hc⟩ := full
  obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have ctr : closedBall c (δ/2) ⊆ hull P := (closedBall_subset_ball (by linarith : δ/2<δ)).trans sub
  refine ⟨c,a,b,⟨δ/2,half_pos d,ctr⟩,nn,k,?_,p,u,?_,?_⟩
  · intro i hi
    obtain ⟨z,zl,r⟩ := f i hi
    refine ⟨z,?_⟩
    apply Set.mem_of_subset_of_mem (interior_mono r)
    apply (interior_maximal ball_subset_closedBall isOpen_ball)
    rw [mem_ball, dist_sub_left,dist_smul₀,Real.norm_eq_abs]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left x (abs_nonneg z))
    change |z| * weight (g 0) (g 1) ≤ 1.01 at zl
    linarith only [mul_le_mul_of_nonneg_right zl p.le,p]
  · rw [norm2];linarith only [h]

  · intro i hi j hj
    have kp : 0 < a^2+b^2 := lt_of_lt_of_le (by positivity) h
    exact ⟨link_rate kp (t i hi j hj).1,link_rate kp (t i hi j hj).2⟩

theorem escape {P : Solid} {I : Finset Vertex} {g : Space} {m : ℝ}
    (full : Meter.Full P) (s : Setup P I g m) (p : 0<m) (u : m ≤ 1/1000)
    (few : I.card ≤ 4) : 1+m^2/1360 < number (hull P) := by
  obtain ⟨_,_,_,r⟩ := regularize full s p u few
  exact gain full r
#print axioms escape
end Five.Chord12
