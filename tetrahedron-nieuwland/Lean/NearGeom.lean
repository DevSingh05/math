import NearResidual

/-!
A direct near-regular witness. The two edge arrays may be independent.
Normalize the host's first base to 1 and the moving copy's first base
to a short length a. The labels of the other vertices and the base
endpoints arrange the two sign choices in the statement.
-/
noncomputable section
namespace NearGeom
open Real Tetra
set_option maxHeartbeats 2400000

theorem upper_inside {e : Edges} {a j h z R s B b c v u k : ℝ} {x y w : Row}
    (a0 : 0 < a) (hh : Host e a j h x y w) (r0 : 0 < R)
    (hs : s*a = R) (hb : B*h = s) (high : 0 ≤ c*v-b*k)
    (lo : -2*(X a z b c v u k-j*H B b c v k)+H B b c v k ≤ 1)
    (hi : 2*(X a z b c v u k-j*H B b c v k)+H B b c v k ≤ 1) :
    Inside x y (s*((u+z*(b*v+c*k))/R)) (s*(c*v-b*k)) := by
  have hp : 0 < s := pos_of_mul_pos_left (hs.symm ▸ r0 : 0 < s*a) a0.le
  apply host_inside hh (mul_nonneg hp.le high)
  all_goals
    have Xeq : s*((u+z*(b*v+c*k))/R)=X a z b c v u k := by
      unfold X
      rw [← hs]
      field_simp
    have Yeq : s*(c*v-b*k)/h=H B b c v k := by
      have h0 := hh.hh
      unfold H
      rw [← hb]
      field_simp
    rwa [Xeq,Yeq]

theorem projected {e : Edges} {a j h z R s B b c : ℝ} {x y w : Row} {p : Layout}
    (ha : 0.98 ≤ a) (ha' : a ≤ 1) (hh : Host e a j h x y w)
    (hx : Uniform a p) (hsk : p.r ≤ p.u) (ht : Tilt a h p z R s B)
    (hr : Roll a j p z B b c) (i : I) :
    Inside x y (s*((rowX a p i+z*(b*rowY p i+c*rowZ p i))/R))
      (s*(c*rowY p i-b*rowZ p i)) := by
  have a0 : 0 < a := by linarith
  obtain ⟨h2,h3⟩ := high ha hx hr
  obtain ⟨l2,t2,l3,t3⟩ := sides_ok ha ha' hh.hj hh.hh hh.hh0 hx hsk ht hr
  have r0 := ht.R0
  fin_cases i
  · change Inside x y (s*((-a/2+z*(b*0+c*0))/R)) (s*(c*0-b*0))
    rw [show s*((-a/2+z*(b*0+c*0))/R) = -1/2 by field_simp; linarith only [ht.sA],
        show s*(c*0-b*0)=0 by ring]
    exact host_inside hh le_rfl (by norm_num) (by norm_num)
  · change Inside x y (s*((a/2+z*(b*0+c*0))/R)) (s*(c*0-b*0))
    rw [show s*((a/2+z*(b*0+c*0))/R) = 1/2 by field_simp; linarith only [ht.sA],
        show s*(c*0-b*0)=0 by ring]
    exact host_inside hh le_rfl (by norm_num) (by norm_num)
  · exact upper_inside a0 hh r0 ht.sA ht.hb h2 l2 t2
  · exact upper_inside a0 hh r0 ht.sA ht.hb h3 l3 t3
end NearGeom

namespace Tetra
open NearGeom
set_option maxHeartbeats 2400000
theorem near_fit (e f : Edges) (re : RegularData e) (rf : RegularData f)
    (a : ℝ) (lo : 98/100 ≤ a) (hi : a ≤ 1) (emax : e 0 1 = 1)
    (fmin : f 0 1 = a^2) (eb : ∀ i j, i ≠ j → a^2 ≤ e i j ∧ e i j ≤ 1)
    (fb : ∀ i j, i ≠ j → a^2 ≤ f i j ∧ f i j ≤ 1)
    (skew : f 0 3 - f 1 3 ≤ f 0 2 - f 1 2)
    (aligned : 0 ≤ (e 0 2 - e 1 2) * (f 0 2 - f 1 2 + (f 0 3 - f 1 3))) :
    ∃ (s : ℝ) (x y z u v w : Row), goal + (1-a)/3700 ≤ s ∧
    View e x y z ∧ View f u v w ∧ ∀ i, Inside x y (s*u i) (s*v i) := by
  have ha : 0.98 ≤ a := by linarith
  have a0 : 0 < a := by linarith
  obtain ⟨j,h,x,y,w,hh⟩ := host re emax ha hi (bounded eb)
  obtain ⟨p,eq,hx⟩ := layout ha hi le_rfl hi (bounded fb)
  have ep := eq.e2
  have er := eq.e3
  simp only [sides] at ep er
  have hsk : p.r ≤ p.u := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [ep,er,skew]
  have hsign : 0 ≤ j*(p.u+p.r) := by
    rw [← hh.hj',← ep,← er] at aligned
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
    linarith only [aligned]
  obtain ⟨z,R,s,B,ht⟩ := getTilt ha hi hh hx hsk
  obtain ⟨b,c,hr⟩ := getRoll ha hh.hj hx ht hsign
  have inner := tilt_view (turn (realization rf fmin eq) hr.circle) ht.R0 ht.R2
  exact ⟨s,x,y,w,_,_,_,ht.s0,hh.view,inner,projected ha hi hh hx hsk ht hr⟩

#print axioms near_fit
end Tetra
