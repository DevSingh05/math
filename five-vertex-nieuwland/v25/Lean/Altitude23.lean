import Passage22
/-! A source altitude bound forces a minimum height in normalized
quadrilateral templates. Beyond one half this also reduces the maximum
available area. -/
noncomputable section
namespace Five.Altitude23
open Real
open Bulk20 (Box Lin eval marks contains)
open Stencil22 (Tile first second coord)
open Grid16 (trial)
open Cap22 (span determinant target_area)
set_option maxHeartbeats 8500000
set_option maxRecDepth 30000

variable {a h d e t k w R S β δ : ℝ} {M : Lin} {b : Box} {m : Tile}

def thick (a h d e t β : ℝ) :=
  β^2*(t^2+e^2)≤trial^2*h^2 ∧
  β^2*((h*t)^2+(a*t)^2+(a*e-h*d)^2)≤trial^2*h^2 ∧
  β^2*((h*t)^2+((a-1)*t)^2+((a-1)*e-h*d)^2)≤trial^2*h^2

def energy (a h d e t x y z : ℝ) :=
  (x+a*y-z*d)^2+(h*y-z*e)^2+(z*t)^2

lemma perpendicular {u v s X Y Z p : ℝ} (ph : 0<h) (tk : trial^2≤k)
    (small : β^2*(u^2+v^2+s^2)≤trial^2*h^2)
    (eq : u*X+v*Y+s*Z=h*p) :
    (β*p)^2 ≤ k*(X^2+Y^2+Z^2) := by
  have cs : (u*X+v*Y+s*Z)^2 ≤ (u^2+v^2+s^2)*(X^2+Y^2+Z^2) := by
    linarith only [sq_nonneg (u*Y-v*X),sq_nonneg (u*Z-s*X),sq_nonneg (v*Z-s*Y)]
  rw [eq] at cs
  have hk := small.trans (mul_le_mul_of_nonneg_right tk (sq_nonneg h))
  have a0 := mul_le_mul_of_nonneg_left cs (sq_nonneg β)
  have b0 := mul_le_mul_of_nonneg_right hk (show 0≤X^2+Y^2+Z^2 by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ph)
  linarith only [a0,b0]

lemma lower (ph : 0<h) (tk : trial^2≤k) (small : thick a h d e t β)
    (x y z : ℝ) :
    let H := k*energy a h d e t x y z
    (β*t*x)^2≤H ∧ (β*t*y)^2≤H ∧ (β*t*(x+y))^2≤H := by
  dsimp only [energy]
  rw [show β*t*x=β*(t*x) by ring,show β*t*y=β*(t*y) by ring,
    show β*t*(x+y)=β*(t*(x+y)) by ring]
  refine ⟨perpendicular (u:=h*t) (v:=-a*t) (s:=h*d-a*e) ph tk ?_ (by ring),
    perpendicular (u:=0) (v:=t) (s:=e) ph tk ?_ (by ring),
    perpendicular (u:=h*t) (v:=-(a-1)*t) (s:=h*d-(a-1)*e) ph tk ?_ (by ring)⟩
  · linarith only [small.2.1]
  · linarith only [small.1]
  · linarith only [small.2.2]

lemma kernel (u v : ℝ) : ∃ x y : ℝ, (x≠0 ∨ y≠0) ∧ u*x+v*y=0 := by
  by_cases h : u=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
  exact ⟨-v,u,Or.inr h,by ring⟩

lemma strip {q : Fin 3 → ℝ} {B D x y H : ℝ} (qb : ∀ i, q i=0 ∨ q i=B)
    (p : 0≤B) (h : B≤D) (x0 : (D*x)^2≤H) (y0 : (D*y)^2≤H) (z0 : (D*(x+y))^2≤H) :
    (eval (marks q) x y)^2≤H := by
  have b0 (u : ℝ) (z : (D*u)^2≤H) : (B*u)^2≤H := by
    have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2) (sq_nonneg u)
    linarith only [z,l]
  have e := b0 x x0
  have f := b0 y y0
  have g := b0 (x+y) z0
  have z := (sq_nonneg _).trans x0
  unfold eval marks
  rcases qb 0 with a|a <;> rcases qb 1 with b|b <;> rcases qb 2 with c|c <;>
    rw [a,b,c] <;> linarith only [e,f,g,z]

lemma height (ph : 0<h) (pt : 0<t) (o : R^2+S^2=1) (pw : 0<w) (hw : w≤1)
    (loc : contains b a h d e t) (tk : trial^2≤k) (small : thick a h d e t β)
    (z : Metric22.certificate b (first m w) (second m 1) M k R S)
    (hy : 0≤m.y) (hu : δ≤β) (hv : δ≤β*t) : δ<m.y := by
  by_contra! low
  let A := first m w
  let F := second m 1
  let g := R*d+S*e
  have bound (x y : ℝ) (ne : x≠0 ∨ y≠0) :
      k*energy a h d e t x y (eval M x y) <
        (eval A x y+eval F x y*g)^2+(eval F x y*t)^2 :=
    sub_pos.mp (Metric22.sound o ((sq_nonneg _).trans tk) loc z ne)
  cases hs : m.swap
  · obtain ⟨x,y,n,e0⟩ := kernel (A.1+F.1*g) (A.2+F.2*g)
    have h0 : eval A x y+eval F x y*g=0 := by unfold eval;linarith only [e0]
    have u := bound x y n
    rw [h0,zero_pow (by decide : 2≠0),zero_add] at u
    let q : Fin 3 → ℝ := fun i => t*(coord m i).2
    have choice (i) : q i=0 ∨ q i=m.y*t := by
      unfold q coord
      rw [hs]
      generalize m.order i=j
      fin_cases j <;> simp [mul_comm]
    have eq : eval F x y*t=eval (marks q) x y := by
      unfold F second eval marks q;ring
    rw [eq] at u
    obtain ⟨a0,b0,c0⟩ := lower ph tk small x y (eval M x y)
    exact u.not_ge (strip choice (mul_nonneg hy pt.le) (mul_le_mul_of_nonneg_right (low.trans hu) pt.le) a0 b0 c0)
  · obtain ⟨x,y,n,e0⟩ := kernel F.1 F.2
    have h0 : eval F x y=0 := e0
    have u := bound x y n
    rw [h0,zero_mul,add_zero,zero_mul,zero_pow (by decide : 2≠0),add_zero] at u
    let q : Fin 3 → ℝ := fun i => w*(coord m i).1
    have choice (i) : q i=0 ∨ q i=w*m.y := by
      unfold q coord
      rw [hs]
      generalize m.order i=j
      fin_cases j <;> simp
    have hw0 : w*m.y≤β*t := by
      exact (mul_le_of_le_one_left hy hw).trans (low.trans hv)
    obtain ⟨a0,b0,c0⟩ := lower ph tk small x y (eval M x y)
    exact u.not_ge (strip choice (mul_nonneg pw.le hy) hw0 a0 b0 c0)

lemma terminal (s : Band22.adaptive b ∨ Band22.fixed b) :
    ∃ w R S m, R^2+S^2=1 ∧ 0<w ∧ w≤Band22.floor b R S ∧
      Stencil22.admissible m (1/2) (1/2) ∧ Stencil22.test b w R S 1 m := by
  rcases s with ⟨n,p,k⟩|⟨w,R,S,o,pw,f,labels⟩
  · obtain ⟨i,z⟩ := Band22.choose p (show (0:ℝ)≤1/2 by norm_num) le_rfl
    obtain ⟨w,R,S,o,pw,f,labels⟩ := k i
    obtain ⟨m,g,v⟩ := labels i 1 (by norm_num)
    exact ⟨w,R,S,m,o,pw,f,Band22.fit g z z,v⟩
  obtain ⟨m,g,v⟩ := labels 1 (by norm_num) (1/2) (1/2) (by norm_num) le_rfl (by norm_num) le_rfl
  exact ⟨w,R,S,m,o,pw,f,g,v⟩

/-- Once the three projected altitudes require more than half the
vertical range, the doubled area available to the target decreases. -/
theorem general (s : Band22.adaptive b ∨ Band22.fixed b)
    (loc : contains b a h d e t)
    (ph : 0<h) (pt : 0<t) (l : a^2+h^2≤1) (u : (a-1)^2+h^2≤1)
    (hb : 1/2≤δ) (hu : δ≤β) (hv : δ≤β*t) (small : thick a h d e t β) :
    trial^4*h^2 < (2*δ*(1-δ))^2*(d^2+e^2+t^2) := by
  obtain ⟨w,R,S,m,o,pw,f,g,M,k,tk,z⟩ := terminal s
  have w1 : w≤1 := by
    apply (f.trans (Band22.available loc)).trans
    exact max_le (by simpa using span o 1 0 (by norm_num))
      (max_le (span o a h l) (span o (a-1) h u))
  have pk := (sq_nonneg _).trans tk
  let A := first m w
  let F := second m 1
  let G := R*d+S*e
  have v := determinant (a:=a) (h:=h) (d:=d) (e:=e) (i:=A.1+F.1*G)
    (j:=A.2+F.2*G) (l:=F.1*t) (m:=F.2*t) M pk pt (by
      intro x y ne
      have q := Metric22.sound o pk loc z ne
      change 0 < Metric22.cost (eval A x y) (eval F x y) x y (eval M x y) k R S a h d e t at q
      unfold Metric22.cost at q
      rw [show (A.1+F.1*G)*x+(A.2+F.2*G)*y=eval A x y+eval F x y*(R*d+S*e)
            by unfold eval G;ring,
          show F.1*t*x+F.2*t*y=eval F x y*t by unfold eval;ring]
      exact sub_pos.mp q)
  have area : ((A.1+F.1*G)*(F.2*t)-F.1*t*(A.2+F.2*G))^2 ≤
      (w*t)^2*(m.b*m.y)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (target_area m) (sq_nonneg (w*t)))
    apply le_of_eq
    unfold A F first second marks
    ring
  obtain ⟨b0,_,_,_,y0,left,right⟩ := g
  have minY := height ph pt o pw w1 loc tk small z y0 hu hv
  simp only [ite_self] at left right
  have cap : m.b + 2*m.y ≤ 2 := by linarith only [left,right]
  have lb := mul_nonneg b0 y0
  have ub : m.b*m.y ≤ 2*δ*(1-δ) := by
    have gap := mul_nonneg (sub_nonneg.mpr minY.le) (show 0≤m.y+δ-1 by linarith only [hb,minY])
    linarith only [gap,mul_le_mul_of_nonneg_right cap y0]
  have h0 := mul_le_mul (pow_le_pow_left₀ (mul_pos pw pt).le
      (show w*t≤t by simpa using mul_le_mul_of_nonneg_right w1 pt.le) 2)
      (pow_le_pow_left₀ lb ub 2) (sq_nonneg _) (sq_nonneg _)
  have d0 := mul_le_mul_of_nonneg_right (area.trans h0)
    (show 0≤d^2+e^2+t^2 by positivity)
  have l0 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) tk 2)
    (sq_nonneg (h*t))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [l0,v,d0]



theorem necessary (s : Band22.adaptive b ∨ Band22.fixed b)
    (loc : contains b a h d e t)
    (ph : 0<h) (ht : 1≤t) (l : a^2+h^2≤1) (u : (a-1)^2+h^2≤1)
    (hb : 1/2≤β) (small : thick a h d e t β) :
    trial^4*h^2 < (2*β*(1-β))^2*(d^2+e^2+t^2) :=
  general s loc ph (zero_lt_one.trans_le ht) l u hb le_rfl
    (le_mul_of_one_le_right (by linarith only [hb]) ht) small

/-- The previous half-area requirement is satisfied strictly. -/
theorem old_area :
    4*trial^4*(0.7:ℝ)^2 < 0.855^2+0^2+1.14^2 := by
  norm_num [trial]

theorem blocked (loc : contains b 0.5 0.7 0.855 0 1.14) :
    ¬(Band22.adaptive b ∨ Band22.fixed b) := by
  intro z
  have q := necessary (β:=0.6) z loc (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [thick,trial])
  norm_num [trial] at q

#print axioms height
#print axioms general
#print axioms necessary
#print axioms old_area
#print axioms blocked
end Five.Altitude23
