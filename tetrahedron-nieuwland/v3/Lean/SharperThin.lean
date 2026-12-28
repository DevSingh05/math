import Thin
noncomputable section
namespace Passage
open Real
set_option maxHeartbeats 3000000

def Crit24 (x h s a : ℝ) : Prop := ∀ k z : ℝ, k=x ∨ k=1-x → z^2+a^2 ≤ 1 → s*(k*a+h*z)<1

theorem placeCut24 {x h s L b a : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (ok : Triangle L b a) (cert : Crit24 x h s a) (base : 2*s*h < 1) (vert : 3*s^2 < 4) :
    ∃ X Y : ℝ, Interior x h X Y ∧ Interior x h (X+s*h*L) Y ∧
      Interior x h (X+s*h*b) (Y+s*h*a) := by
  obtain ⟨ha,hL⟩ := altitude ok
  obtain ⟨hl,hb,hb',hp,p,r⟩ := ok
  have h0 : 0 < 1-s*h*L := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ s*h by positivity)]
  have h1 : 0 < 1-(1-x)*(s*a)-s*h*b := by linarith [cert (1-x) b (Or.inr rfl) p]
  have h2 : x*(s*a)-s*h*b < 1-s*h*L := by linarith [cert x (L-b) (Or.inl rfl) r]
  have h3 : x*(s*a)-s*h*b < 1-(1-x)*(s*a)-s*h*b := by
    have m := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    nlinarith [sq_nonneg (s*a-1)]
  let lo := max 0 (x*(s*a)-s*h*b)
  let hi := min (1-s*h*L) (1-(1-x)*(s*a)-s*h*b)
  have sep : lo < hi := max_lt (lt_min h0 h1) (lt_min h2 h3)
  let e := (hi-lo)/3
  have he : 0 < e := by unfold e; linarith
  have m1 : lo+2*e < 1-s*h*L := by
    unfold e; linarith [show hi ≤ 1-s*h*L from min_le_left _ _]
  have m2 : lo+2*e < 1-(1-x)*(s*a)-s*h*b := by
    unfold e; linarith [show hi ≤ 1-(1-x)*(s*a)-s*h*b from min_le_right _ _]
  have b0 : 0 ≤ lo := le_max_left _ _
  have b1 : x*(s*a)-s*h*b ≤ lo := le_max_right _ _
  have pos := mul_pos (show 0 < s*h by positivity) (show 0 < L by linarith)
  refine ⟨lo+e+x*e,h*e,⟨e,rfl,he,by linarith,by linarith⟩,
    ⟨e,rfl,he,by linarith,by linarith⟩,⟨e+s*a,by ring,by positivity,by linarith,by linarith⟩⟩

theorem fitCut24 {x h s u v : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1)
    (cert : ∀ a : ℝ, 0 ≤ a → 4*a^2 ≤ 3 → a ≤ v → 2*a^2 ≤ 1+u → Crit24 x h s a) (base : 2*s*h < 1) (vert : 3*s^2 < 4) : StrictFit x h u v s := by
  by_cases h0 : (1-u)^2+v^2 ≤ 1
  · have ok : Triangle 1 u v :=
      ⟨le_rfl, by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v], hv, hd, h0⟩
    obtain ⟨X,Y,i,j,k⟩ := placeCut24 hh hs ok (cert v hv (altitude ok).1 le_rfl (by nlinarith)) base vert
    refine ⟨1,0,X,Y,by norm_num,i,?_,?_⟩
    · simpa using j
    · simpa using k
  · let L := √((1-u)^2+v^2)
    have eq : L^2 = (1-u)^2+v^2 := Real.sq_sqrt (by positivity)
    have hL : 1 ≤ L := by nlinarith [show 0 ≤ L from Real.sqrt_nonneg _]
    have pos : 0 < L := by linarith
    let b := (1-u)/L
    let a := v/L
    have hb : 0 ≤ b := div_nonneg (by nlinarith [sq_nonneg v]) pos.le
    have hb' : b ≤ L := (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg v])
    have ha : 0 ≤ a := div_nonneg hv pos.le
    have rot : b^2+a^2 = 1 := by unfold b a; field_simp; linarith
    have other : (L-b)^2+a^2 ≤ 1 := by
      have g : b*L=1-u := div_mul_cancel₀ _ pos.ne'
      nlinarith
    have ok : Triangle L b a := ⟨hL,hb,hb',ha,rot.le,other⟩
    have av : a ≤ v := by
      unfold a
      exact (div_le_iff₀ pos).mpr (by nlinarith)
    have small : 2*a^2 ≤ 1+u := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
      have az : a*L = v := div_mul_cancel₀ _ pos.ne'
      have ku : u ≤ 1 := by nlinarith [sq_nonneg v]
      rw [mul_assoc, ← mul_pow,az,eq]
      linarith only [mul_nonneg (sub_nonneg.mpr ku) (sub_nonneg.mpr hd)]
    obtain ⟨X,Y,i,j,k⟩ := placeCut24 hh hs ok (cert a ha (altitude ok).1 av small) base vert
    have e : b+(-b*u - -a*v) = L := by unfold b a; field_simp; linarith
    have f : a+(-a*u + -b*v) = 0 := by unfold b a; field_simp; ring
    refine ⟨-b,-a,X+s*h*b,Y+s*h*a,by nlinarith,k,?_,?_⟩
    · simpa only [mul_neg,add_neg_cancel_right] using i
    · rw [add_assoc, ← mul_add, e, add_assoc Y, ← mul_add, f, mul_zero, add_zero]
      exact j

theorem critBound24 {x h u v : ℝ} (hh : 0 < h) (bound : h ≤ 6/25)
    (left : x^2+h^2 ≤ 1) (right : (1-x)^2+h^2 ≤ 1)
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1)
    (easy : (7/100 ≤ x ∧ x ≤ 93/100) ∨ u ≤ 35/100 ∨ v ≤ 822/1000) :
    StrictFit x h u v (16/15) := by
  apply fitCut24 hh (by norm_num) hv hd _ (by linarith) (by norm_num)
  intro a pa ha av au k z side hz
  have ca : a ≤ 8661/10000 := by nlinarith
  rcases easy with mid|lo
  · have ck : k ≤ 93/100 := by rcases side with rfl|rfl <;> linarith
    have tz : z ≤ 2-1732/1000*a := by
      nlinarith [sq_nonneg (z-1/2),sq_nonneg (a-866/1000)]
    linarith only [mul_le_mul_of_nonneg_left tz hh.le, mul_le_mul_of_nonneg_right ck pa,
      mul_nonneg (sub_nonneg.mpr ca) (show 0 ≤ 93/100 - 1732/1000*h by linarith),bound]
  · have aa : a ≤ 822/1000 := by rcases lo with lo|lo <;> nlinarith
    have ck : k^2+h^2 ≤ 1 := by rcases side with rfl|rfl <;> assumption
    have hk : k ≤ 9708/10000 + 247/1000*(6/25-h) := by
      nlinarith [sq_nonneg (k-9708/10000), sq_nonneg (h-9708/10000*(247/1000))]
    have tz : z ≤ 57/100 + 144/100*(822/1000-a) := by
      nlinarith [sq_nonneg (z-57/100),sq_nonneg (a-57/100*(144/100))]
    linarith only [mul_le_mul_of_nonneg_left tz hh.le, mul_le_mul_of_nonneg_right hk pa,
      mul_nonneg (sub_nonneg.mpr aa) (show 0 ≤ 9708/10000 + 247/1000*(6/25-h) - 144/100*h by linarith),
      bound]
end Passage

namespace Tetra
open Real
set_option maxHeartbeats 2500000

def Room24 (x X t : ℝ) : Prop := 0 ≤ t ∧ x*t ≤ X ∧ X+(1-x)*t ≤ 15/16

def Tilt24 (x y h u v : ℝ) : Prop :=
  ∃ c p a b l : ℝ, c^2+p^2 = 1 ∧ a^2+b^2 = 1 ∧
    Room24 x l 0 ∧ Room24 x (l+c) 0 ∧
    Room24 x (l+c*x-p*h*b) a ∧ Room24 x (l+c*y+p*h*(a*v-b*u)) (a*u+b*v)

theorem room_mirror24 {x X t : ℝ} (m : Room24 (1-x) X t) : Room24 x (15/16-X) t := by
  obtain ⟨a,b,c⟩ := m
  exact ⟨a,by linarith,by linarith⟩

theorem tilt_mirror24 {x y h u v : ℝ} (m : Tilt24 (1-x) (1-y) h u v) : Tilt24 x y h u v := by
  obtain ⟨c,p,a,b,l,cp,ab,A,B,C,D⟩ := m
  refine ⟨c,-p,a,b,15/16-(l+c),by linarith,ab,room_mirror24 B,?_,?_,?_⟩
  · convert room_mirror24 A using 1; ring
  · convert room_mirror24 C using 1; ring
  · convert room_mirror24 D using 1; ring

theorem upper_tangent24 {u v : ℝ} (hd : u^2 + v^2 ≤ 1) :
    v ≤ 1081/1000 - 41/100*u := by
  nlinarith only [hd,sq_nonneg (u-41/100*925/1000),sq_nonneg (v-925/1000)]

theorem tilt_small_y24 {x y h u v : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (ph : 0 < h) (qh : h ≤ 6/25) (h16 : 16/100 ≤ h) (lo : 35/100 ≤ u)
    (hi : u ≤ 57/100) (hv : 822/1000 ≤ v)
    (tv : v ≤ 1081/1000 - 41/100*u)
    (qy : (272/353)*y ≤ 1081/1000 - 41/100*u + (225/353)*(6/25)*(1-u) - 937/1000) :
    Tilt24 x y h u v := by
  let a : ℝ := 117/125
  let b : ℝ := 44/125
  let c : ℝ := 15/17
  let p : ℝ := 8/17
  let l := x*(a-c)+p*h*b
  have lp : 0 ≤ l := by unfold l a c p b; linarith
  have lc : l + c ≤ 15/16 := by unfold l a c p b; linarith
  refine ⟨c,p,a,b,l,by norm_num [c,p],by norm_num [a,b],?_,?_,?_,?_⟩
  · unfold Room24
    exact ⟨by norm_num,by linarith,by unfold c at lc; linarith⟩
  · unfold Room24
    exact ⟨by norm_num,by unfold c; linarith,by linarith⟩
  · unfold Room24 l
    exact ⟨by norm_num [a],by linarith,by unfold a; linarith⟩
  · have pw : 0 ≤ p*(a*v-b*u) := by unfold p a b; linarith
    have dm : 0 ≤ a - (a*u+b*v) := by unfold a b; linarith
    have wd := mul_nonneg ph.le pw
    have xd := mul_nonneg px dm
    have xu := mul_nonneg (sub_nonneg.mpr qx) dm
    have wh := mul_nonneg (sub_nonneg.mpr qh) pw
    unfold Room24 l
    refine ⟨by unfold a b; linarith,?_,?_⟩
    · have pw' : 25/100 ≤ p*(a*v-b*u) := by unfold p a b; linarith
      have hpw := mul_le_mul_of_nonneg_left pw' ph.le
      unfold a b c p at *
      linarith only [xd,hpw,h16,py,qx]
    · unfold a b c p at *
      linarith only [xu,wh,lo,hi,tv,qy,qh,px]

theorem tilt_large_y24 {x y h u v r a b : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (qy : y ≤ 1) (ph : 0 < h) (qh : h ≤ 6/25)
    (lo : 35/100 ≤ u) (hi : u ≤ 57/100)
    (pr : 0 < r) (qr : r ≤ 1)
    (pa : 822/1000 ≤ a) (qa : a ≤ 937/1000) (pb : u ≤ b) (qb : b ≤ 57/100)
    (ab : a^2+b^2=1) (vert : a*u-b*v=0) (hor : a*v+b*u=r)
    (z : a + (225/353)*(6/25)*(1-u) - 937/1000 ≤ (272/353)*y) :
    Tilt24 x y h u v := by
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
  have diff : h*r-h*b ≤ 6/25*(1-u) := by
    linarith only [mul_le_mul_of_nonneg_left qr ph.le,
      mul_le_mul_of_nonneg_left pb ph.le,mul_le_mul_of_nonneg_right qh (show 0 ≤ 1-u by linarith)]
  have pos : 0 ≤ (p*h)*r := by unfold p; positivity
  have l₁ : L ≤ l := le_max_left _ _
  have l₂ : D ≤ l := le_max_right _ _
  have lp : 0 ≤ l := le_trans (show 0 ≤ L from add_nonneg xa (mul_nonneg (mul_nonneg (by norm_num [p]) ph.le) (by linarith))) l₁
  have lc : l+c ≤ 15/16 := by
    apply (le_sub_iff_add_le).mp
    apply max_le
    · unfold L c p at *; linarith only [xb,hb']
    · unfold D c p at *; linarith only [hr,py]
  have col : l ≤ L+(15/16-a) := by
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

theorem tilted24 {x y h u v : ℝ} (px : 0 ≤ x) (qx : x ≤ 7/100)
    (py : 0 ≤ y) (qy : y ≤ 1) (ph : 0 < h) (qh : h ≤ 6/25) (h16 : 16/100 ≤ h)
    (lo : 35/100 ≤ u) (hv : 822/1000 ≤ v) (hd : u^2+v^2 ≤ 1) :
    Tilt24 x y h u v := by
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
  rcases le_total (a + (225/353)*(6/25)*(1-u) - 937/1000) ((272/353)*y) with z | z
  · exact tilt_large_y24 px qx py qy ph qh lo hi pr qr pa qa pb qb ab vert hor z
  · apply tilt_small_y24 px qx py ph qh h16 lo hi hv (upper_tangent24 hd)
    have t : a ≤ 1081/1000 - 41/100*b := upper_tangent24 (by linarith)
    linarith
end Tetra

namespace Tetra
open Real
set_option maxHeartbeats 1600000

theorem sliver24 : Passage.Works (16/100) (16/15) := by
  apply (Passage.law (16/100) (16/15) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
  norm_num [Passage.inferred]

theorem room_inside24 (x y h u X t : ℝ) (m : Room24 x X t) :
    Inside (tx x y) (ty h u) (16/15*X) (16/15*(h*t)) := by
  obtain ⟨pt,l,q⟩ := m
  let z := 16/15*t
  let b := 16/15*X-x*z
  refine ⟨![1-b-z,b,z,0],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [b,z] <;> linarith
  all_goals simp [b,z,Fin.sum_univ_four,tx,ty]; ring

theorem tilted_view24 {e : Edges} {X Y Z : Row} (view : View e X Y Z)
    (c p a b l : ℝ) (cp : c^2+p^2=1) (ab : a^2+b^2=1) :
    View e (fun i => l+c*X i+p*(a*Z i-b*Y i))
      (fun i => a*Y i+b*Z i) (fun i => -p*X i+c*(a*Z i-b*Y i)) := by
  intro i j
  have ca := congrArg (fun s => s*((X i-X j)^2+((a*Z i-b*Y i)-(a*Z j-b*Y j))^2)) cp
  have db := congrArg (fun s => s*((Y i-Y j)^2+(Z i-Z j)^2)) ab
  linarith only [ca,db,view i j]

theorem tilt_fits24 {e : Edges} {x y h u v : ℝ} (view : View e (tx x y) (ty h u) (tz h v))
    (pose : Tilt24 x y h u v) : Fits e (16/15) := by
  obtain ⟨c,p,a,b,l,cp,ab,A,B,C,D⟩ := pose
  refine ⟨_,_,_,_,_,_,view,tilted_view24 view c p a b l cp ab,?_⟩
  intro i
  fin_cases i
  · simpa [tx,ty,tz] using room_inside24 x y h u _ _ A
  · simpa [tx,ty,tz] using room_inside24 x y h u _ _ B
  · simp [tx,ty,tz]
    convert room_inside24 x y h u _ _ C using 1 <;> simp [tx,ty] <;> ring
  · simp [tx,ty,tz]
    convert room_inside24 x y h u _ _ D using 1 <;> simp [tx,ty] <;> ring

theorem oriented_sharper {e : Edges} (rd : RegularData e) (ab : e 0 1 = 1)
    (ok : ¬ Impossible e) (large : ∀ i j, e i j ≤ 1)
    (low : ht e 2 ≤ 36/625) (cmp : ht e 3 ≤ ht e 2) :
    Fits e (16/15) := by
  obtain ⟨h,u,v,h0,hv,hd,eq,ew,ev⟩ := coord cmp (normalPSD rd ab ok)
  have view := faceView e rd ab h u v eq ew ev
  let x := foot e 2
  let y := foot e 3
  let s : ℝ := 16/15
  have ps : 0 < s := by norm_num [s]
  rcases h0.eq_or_lt with z|p
  · subst h
    refine ⟨_,_,_,tz 0 v,ty 0 u, tx x y,view,?_,?_⟩
    · intro i j
      unfold x y
      linarith only [view i j]
    · intro i
      refine ⟨e₀,⟨?_,?_⟩,?_,?_⟩
      · intro k; fin_cases k <;> norm_num [e₀]
      all_goals fin_cases i <;> simp [e₀,Fin.sum_univ_four,tx,ty,tz]
  have c0 : h ≤ 6/25 := by nlinarith
  have c1 : x^2+h^2 ≤ 1 := by unfold x; unfold ht at eq; linarith [large 0 2]
  have c2 : (1-x)^2+h^2 ≤ 1 := by
    unfold ht foot at eq
    unfold x foot
    linarith [large 1 2]
  have choice : Passage.StrictFit x h u v s ∨ Tilt24 x y h u v := by
    rcases le_total h (16/100) with tiny | h16
    · exact Or.inl (sliver24 h x u v p tiny c1 c2 hv hd)
    by_cases easy : (7/100 ≤ x ∧ x ≤ 93/100) ∨ u ≤ 35/100 ∨ v ≤ 822/1000
    · exact Or.inl (Passage.critBound24 p c0 c1 c2 hv hd easy)
    right
    push Not at easy
    obtain ⟨easy,hu,hw⟩ := easy
    have px : 0 ≤ x := by nlinarith [sq_nonneg h]
    have qx : x ≤ 1 := by nlinarith [sq_nonneg h]
    have q3 : 0 ≤ ht e 3 := by rw [← ev]; positivity
    have py : 0 ≤ y := by
      unfold ht at q3
      unfold y
      unfold foot at q3 ⊢
      linarith only [q3,large 1 3,sq_nonneg ((1+e 0 3-e 1 3)/2)]
    have qy : y ≤ 1 := by
      unfold ht at q3
      unfold y
      nlinarith [large 0 3]
    rcases le_total x (7/100) with h₁|h₂
    · exact tilted24 px h₁ py qy p c0 h16 hu.le hw.le hd
    · apply tilt_mirror24
      exact tilted24 (by linarith) (by linarith [easy h₂]) (by linarith) (by linarith)
        p c0 h16 hu.le hw.le hd
  rcases choice with cut|tilt
  case inr => exact tilt_fits24 view tilt
  obtain ⟨c,d,X,Y,rot,i,j,k⟩ := cut
  let U : Row := fun n => X/s + (c*ty h u n - d*tz h v n)
  let V : Row := fun n => Y/s + (d*ty h u n + c*tz h v n)
  refine ⟨_,_,_,U,V,tx x y,view,?_,?_⟩
  · intro m n
    unfold U V x y
    have scale := congrArg (fun q => q*((ty h u m-ty h u n)^2+(tz h v m-tz h v n)^2)) rot
    linarith only [view m n,scale]
  · intro n
    apply bary_face
    change Passage.Interior x h (s*U n) (s*V n)
    unfold U V
    rw [mul_add s, mul_add s (Y/s), mul_div_cancel₀ _ ps.ne', mul_div_cancel₀ _ ps.ne']
    fin_cases n
    · simpa [ty,tz] using i
    · simpa [ty,tz] using i
    · simp [ty,tz]
      convert j using 1 <;> unfold s <;> ring
    · simp [ty,tz]
      convert k using 1 <;> unfold s <;> ring

theorem oriented_sharper_lt {e : Edges} (rd : RegularData e) (ab : e 0 1 = 1)
    (ok : ¬ Impossible e) (large : ∀ i j, e i j ≤ 1)
    (low : ht e 2 < 36/625) (cmp : ht e 3 ≤ ht e 2) :
    Fits e (16/15) := oriented_sharper rd ab ok large low.le cmp

#print axioms oriented_sharper
#print axioms oriented_sharper_lt
end Tetra
