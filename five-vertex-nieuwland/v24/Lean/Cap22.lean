import Band22
import Example22
/-! A necessary area budget for the terminal crossing and height bands.
It applies to all horizontal directions and all real template parameters. -/
noncomputable section
namespace Five.Cap22
open Real
open Bulk20 (Box Lin eval marks contains)
open Stencil22 (Tile first second coord)
open Band22 (start stop good)
open Grid16 (trial)
set_option maxHeartbeats 10500000
set_option maxRecDepth 26000

lemma volume (a b c x y z d e t : ℝ) :
    ((b*z-c*y)*d+(c*x-a*z)*e+(a*y-b*x)*t)^2 ≤
      (a^2+b^2+c^2)*(x^2+y^2+z^2)*(d^2+e^2+t^2) := by
  have h : 0 ≤ (a*x+b*y+c*z)^2*(d^2+e^2+t^2) +
      ((c*x-a*z)*t-(a*y-b*x)*e)^2 +
      ((a*y-b*x)*d-(b*z-c*y)*t)^2 +
      ((b*z-c*y)*e-(c*x-a*z)*d)^2 := by positivity
  linarith only [h]

lemma combine {p k u v S h w : ℝ} (pp : 0<p) (pk : 0≤k) (ps : 0<S)
    (pv : 0≤v) (a : k*u<p) (b : k*v<p*w) (d : (p*h)^2≤u*v*S) :
    k^2*h^2 < w*S := by
  have g := (mul_le_mul_of_nonneg_right a.le (mul_nonneg pk pv)).trans_lt
    (mul_lt_mul_of_pos_left b pp)
  have r := mul_lt_mul_of_pos_right g ps
  have l := mul_le_mul_of_nonneg_left d (sq_nonneg k)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
  linarith only [r,l]

lemma determinant {a h d e t i j l m k : ℝ} (M : Lin) (pk : 0≤k) (pt : 0<t)
    (g : ∀ x y : ℝ, (x≠0 ∨ y≠0) →
      k*((x+a*y-eval M x y*d)^2+(h*y-eval M x y*e)^2+(eval M x y*t)^2) <
      (i*x+j*y)^2+(l*x+m*y)^2) :
    k^2*(h*t)^2 < (i*m-l*j)^2*(d^2+e^2+t^2) := by
  let p := i^2+l^2
  let x := -(i*j+l*m)
  let D := eval M 1 0
  let F := eval M x p
  let u := (1-D*d)^2+(-D*e)^2+(-D*t)^2
  let v := (x+a*p-F*d)^2+(h*p-F*e)^2+(-F*t)^2
  have a0 : k*u<p := by
    simpa [u,D,p] using g 1 0 (Or.inl one_ne_zero)
  have pp : 0<p := (mul_nonneg pk (by unfold u;positivity)).trans_lt a0
  have b0 : k*v<p*(i*m-l*j)^2 := by
    rw [show p*(i*m-l*j)^2=(i*x+j*p)^2+(l*x+m*p)^2 by unfold x p;ring]
    simpa [v,F] using g x p (Or.inr pp.ne')
  refine combine pp pk (by positivity) (by unfold v;positivity) a0 b0 ?_
  have q := volume (1-D*d) (-D*e) (-D*t) (x+a*p-F*d) (h*p-F*e) (-F*t) d e t
  convert q using 2
  ring

lemma span {R S : ℝ} (o : R^2+S^2=1) (x y : ℝ) (z : x^2+y^2≤1) :
    |x*R+y*S| ≤ 1 := by
  have b : (x*R+y*S)^2 ≤ 1 := by
    linarith only [z,sq_nonneg (x*S-y*R),congrArg (fun u => (x^2+y^2)*u) o]
  exact abs_le.mpr ⟨by linarith only [b,sq_nonneg (x*R+y*S+1)],
    by linarith only [b,sq_nonneg (x*R+y*S-1)]⟩

def rate (n : ℕ) : ℝ := (2*(n:ℝ)+1)/(4*((n:ℝ)+1))

lemma limit {n : ℕ} {i : Fin n} {m : Tile}
    (last : i.val+1=n) (g : good m i i) :
    0≤m.b*m.y ∧ m.b*m.y≤rate n := by
  have pn : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have ir : (i.val:ℝ)+1=n := by exact_mod_cast last
  have L : start i=((n:ℝ)-1)/(2*n) := by unfold start;rw [show (i.val:ℝ)=n-1 by linarith]
  have H : stop i=1/2 := by unfold stop;rw [ir];field_simp
  unfold good at g
  rw [ite_self] at g
  obtain ⟨b,_,_,_,y,p,q⟩ := g
  rw [H] at p
  rw [H,L] at q
  field_simp at q
  have u : (2*(n:ℝ)+1)*m.y+(n+1)*m.b ≤ 2*(n:ℝ)+1 := by
    linarith only [q,mul_le_mul_of_nonneg_left p pn.le]
  refine ⟨mul_nonneg b y,(le_div_iff₀ (by positivity : 0<4*((n:ℝ)+1))).mpr ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(n:ℝ)+1)
  linarith only [mul_le_mul_of_nonneg_left u (show 0≤4*((n:ℝ)+1)*m.b by positivity),
    sq_nonneg (2*((n:ℝ)+1)*m.b-(2*(n:ℝ)+1))]

lemma target_area (m : Tile) :
    (((coord m 1).1-(coord m 0).1)*((coord m 2).2-(coord m 0).2)-
      ((coord m 1).2-(coord m 0).2)*((coord m 2).1-(coord m 0).1))^2 ≤ (m.b*m.y)^2 := by
  unfold Stencil22.coord
  generalize m.order 0=i
  generalize m.order 1=j
  generalize m.order 2=k
  cases m.swap <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num <;> ring_nf <;> first | exact le_rfl | linarith only [sq_nonneg (m.b*m.y)]
theorem necessary {n : ℕ} {i : Fin n} {b : Box} {a h d e t : ℝ}
    (last : i.val+1=n) (s : Band22.side b i) (loc : contains b a h d e t)
    (pt : 0<t) (l : a^2+h^2≤1) (u : (a-1)^2+h^2≤1) :
    trial^4*h^2 < (rate n)^2*(d^2+e^2+t^2) := by
  obtain ⟨w,R,S,o,pw,f,labels⟩ := s
  have w1 : w≤1 := by
    apply (f.trans (Band22.available loc)).trans
    exact max_le (by simpa using span o 1 0 (by norm_num))
      (max_le (span o a h l) (span o (a-1) h u))
  obtain ⟨m,g,M,k,tk,z⟩ := labels i 1 (by norm_num)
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
  obtain ⟨lb,ub⟩ := limit last g
  have h0 := mul_le_mul (pow_le_pow_left₀ (mul_pos pw pt).le
      (show w*t≤t by simpa using mul_le_mul_of_nonneg_right w1 pt.le) 2)
      (pow_le_pow_left₀ lb ub 2) (sq_nonneg _) (sq_nonneg _)
  have d0 := mul_le_mul_of_nonneg_right (area.trans h0)
    (show 0≤d^2+e^2+t^2 by positivity)
  have l0 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) tk 2)
    (sq_nonneg (h*t))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [l0,v,d0]

def sample : Box := ⟨209/512,315/512,240/512,272/512,664/512,1/512,16/512,8/512⟩

theorem no_two : ¬Band22.side sample (1 : Fin 2) := by
  intro h
  have g := necessary (i:=(1:Fin 2)) (a:=210/512) (h:=316/512) (d:=224/512)
    (e:=256/512) (t:=656/512) (by decide) h
    (by norm_num [contains,sample,abs_le]) (by norm_num) (by norm_num) (by norm_num)
  norm_num [trial,rate] at g

#print axioms determinant
#print axioms limit
#print axioms necessary
#print axioms no_two
end Five.Cap22
