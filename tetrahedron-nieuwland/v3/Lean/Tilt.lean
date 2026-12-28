import Thin
noncomputable section
namespace Tetra
open Real
set_option maxHeartbeats 2500000

def Room (x X t : ℝ) : Prop := 0 ≤ t ∧ x*t ≤ X ∧ X+(1-x)*t ≤ 200/213

def Tilt (x y h u v : ℝ) : Prop :=
  ∃ c p a b l : ℝ, c^2+p^2 = 1 ∧ a^2+b^2 = 1 ∧
    Room x l 0 ∧ Room x (l+c) 0 ∧
    Room x (l+c*x-p*h*b) a ∧ Room x (l+c*y+p*h*(a*v-b*u)) (a*u+b*v)

theorem room_mirror {x X t : ℝ} (m : Room (1-x) X t) : Room x (200/213-X) t := by
  obtain ⟨a,b,c⟩ := m
  exact ⟨a,by linarith,by linarith⟩

theorem tilt_mirror {x y h u v : ℝ} (m : Tilt (1-x) (1-y) h u v) : Tilt x y h u v := by
  obtain ⟨c,p,a,b,l,cp,ab,A,B,C,D⟩ := m
  refine ⟨c,-p,a,b,200/213-(l+c),by linarith,ab,room_mirror B,?_,?_,?_⟩
  · convert room_mirror A using 1; ring
  · convert room_mirror C using 1; ring
  · convert room_mirror D using 1; ring

theorem upper_tangent {u v : ℝ} (hd : u^2 + v^2 ≤ 1) :
    v ≤ 1081/1000 - 41/100*u := by
  nlinarith only [hd,sq_nonneg (u-41/100*925/1000),sq_nonneg (v-925/1000)]

theorem tilt_small_y {x y h u v : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (ph : 0 < h) (qh : h ≤ 1/4) (h16 : 16/100 ≤ h) (lo : 35/100 ≤ u)
    (hi : u ≤ 57/100) (hv : 822/1000 ≤ v)
    (tv : v ≤ 1081/1000 - 41/100*u)
    (qy : (272/353)*y ≤ 1081/1000 - 41/100*u + (225/353)*(1/4)*(1-u) - 938/1000) :
    Tilt x y h u v := by
  let a : ℝ := 117/125
  let b : ℝ := 44/125
  let c : ℝ := 15/17
  let p : ℝ := 8/17
  let l := x*(a-c)+p*h*b
  have lp : 0 ≤ l := by unfold l a c p b; linarith
  have lc : l + c ≤ 200/213 := by unfold l a c p b; linarith
  refine ⟨c,p,a,b,l,by norm_num [c,p],by norm_num [a,b],?_,?_,?_,?_⟩
  · unfold Room
    exact ⟨by norm_num,by linarith,by unfold c at lc; linarith⟩
  · unfold Room
    exact ⟨by norm_num,by unfold c; linarith,by linarith⟩
  · unfold Room l
    exact ⟨by norm_num [a],by linarith,by unfold a; linarith⟩
  · have pw : 0 ≤ p*(a*v-b*u) := by unfold p a b; linarith
    have dm : 0 ≤ a - (a*u+b*v) := by unfold a b; linarith
    have wd := mul_nonneg ph.le pw
    have xd := mul_nonneg px dm
    have xu := mul_nonneg (sub_nonneg.mpr qx) dm
    have wh := mul_nonneg (sub_nonneg.mpr qh) pw
    unfold Room l
    refine ⟨by unfold a b; linarith,?_,?_⟩
    · have pw' : 25/100 ≤ p*(a*v-b*u) := by unfold p a b; linarith
      have hpw := mul_le_mul_of_nonneg_left pw' ph.le
      unfold a b c p at *
      linarith only [xd,hpw,h16,py,qx]
    · unfold a b c p at *
      linarith only [xu,wh,lo,hi,tv,qy,qh,px]

theorem tilt_large_y {x y h u v r a b : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (qy : y ≤ 1) (ph : 0 < h) (qh : h ≤ 1/4)
    (lo : 35/100 ≤ u) (hi : u ≤ 57/100)
    (pr : 0 < r) (qr : r ≤ 1)
    (pa : 822/1000 ≤ a) (qa : a ≤ 937/1000) (pb : u ≤ b) (qb : b ≤ 57/100)
    (ab : a^2+b^2=1) (vert : a*u-b*v=0) (hor : a*v+b*u=r)
    (z : a + (225/353)*(1/4)*(1-u) - 938/1000 ≤ (272/353)*y) :
    Tilt x y h u v := by
  let c : ℝ := 272/353
  let p : ℝ := 225/353
  let L := x*(a-c)+p*h*b
  let D := p*h*r-c*y
  let l := max L D
  have xa : 0 ≤ x*(a-c) := mul_nonneg px (by unfold c; linarith)
  have xb : x*(a-c) ≤ 7/100*(937/1000-c) :=
    mul_le_mul qx (by linarith) (by unfold c; linarith) (by norm_num)
  have hb : 0 ≤ h*b := mul_nonneg ph.le (by linarith)
  have hb' := mul_le_mul qh qb (by linarith) (by norm_num)
  have hr := mul_le_mul qh qr pr.le (by norm_num)
  have diff : h*r-h*b ≤ 1/4*(1-u) := by
    linarith only [mul_le_mul_of_nonneg_left qr ph.le,
      mul_le_mul_of_nonneg_left pb ph.le,mul_le_mul_of_nonneg_right qh (show 0 ≤ 1-u by linarith)]
  have pos : 0 ≤ (p*h)*r := by unfold p; positivity
  have l₁ : L ≤ l := le_max_left _ _
  have l₂ : D ≤ l := le_max_right _ _
  have lp : 0 ≤ l := le_trans (show 0 ≤ L from add_nonneg xa (mul_nonneg (mul_nonneg (by norm_num [p]) ph.le) (by linarith))) l₁
  have lc : l+c ≤ 200/213 := by
    apply (le_sub_iff_add_le).mp
    apply max_le
    · unfold L c p at *; linarith only [xb,hb']
    · unfold D c p at *; linarith only [hr,py]
  have col : l ≤ L+(200/213-a) := by
    apply max_le
    · linarith
    · unfold D L p c at *; linarith only [xa,diff,z]
  refine ⟨c,-p,a,-b,l,by norm_num [c,p],by linarith,?_,?_,?_,?_⟩
  · exact ⟨le_rfl,by linarith,by unfold c at lc; linarith⟩
  · exact ⟨le_rfl,by unfold c; linarith,by linarith⟩
  · unfold L at col l₁
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [show a*u + -b*v = 0 by linarith,show a*v - -b*u = r by linarith]
    unfold D at l₂
    exact ⟨le_rfl,by linarith,by unfold c p at *; linarith only [pos,lc,qy]⟩

theorem tilted {x y h u v : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (qy : y ≤ 1) (ph : 0 < h) (qh : h ≤ 1/4) (h16 : 16/100 ≤ h)
    (lo : 35/100 ≤ u) (hv : 822/1000 ≤ v) (hd : u^2+v^2 ≤ 1) :
    Tilt x y h u v := by
  have hi : u ≤ 57/100 := by nlinarith
  let r := √(u^2+v^2)
  have rr : r^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have pr : 0 < r := Real.sqrt_pos_of_pos (by nlinarith)
  have qr : r ≤ 1 := by nlinarith
  let a := v/r
  let b := u/r
  have av : a*r=v := div_mul_cancel₀ _ pr.ne'
  have bu : b*r=u := div_mul_cancel₀ _ pr.ne'
  have pa : 822/1000 ≤ a := by unfold a; apply (le_div_iff₀ pr).mpr; linarith
  have pb : u ≤ b := by unfold b; apply (le_div_iff₀ pr).mpr; nlinarith
  have ab : a^2+b^2=1 := by unfold a b; field_simp; linarith
  have qa : a ≤ 937/1000 := by nlinarith
  have qb : b ≤ 57/100 := by nlinarith
  have vert : a*u-b*v=0 := by unfold a b; field_simp; ring
  have hor : a*v+b*u=r := by unfold a b; field_simp; linarith
  rcases le_total (a + (225/353)*(1/4)*(1-u) - 938/1000) ((272/353)*y) with z | z
  · exact tilt_large_y px qx py qy ph qh lo hi pr qr pa qa pb qb ab vert hor z
  · apply tilt_small_y px qx py ph qh h16 lo hi hv (upper_tangent hd)
    have t : a ≤ 1081/1000 - 41/100*b := upper_tangent (by linarith)
    linarith
end Tetra
