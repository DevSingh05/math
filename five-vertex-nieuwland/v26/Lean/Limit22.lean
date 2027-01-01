import Cap22
/-! The half-area ceiling survives all finite refinements of the
crossing and height intervals. At the middle of both diagonals the
same restriction applies to a point-dependent triangle. -/
noncomputable section
namespace Five.Cap22
open Real
open Bulk20 (Box Lin eval marks contains)
open Stencil22 (Tile first second coord)
open Grid16 (trial)
set_option maxHeartbeats 8500000
set_option maxRecDepth 31000

lemma below (n : ℕ) : rate n<1/2 := by
  unfold rate
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma half {m : Tile} (w : Stencil22.admissible m (1/2) (1/2)) :
    0 ≤ m.b*m.y ∧ m.b*m.y≤1/2 := by
  obtain ⟨b,_,_,_,y,p,q⟩ := w
  simp only [ite_self] at p q
  have z : m.b+2*m.y≤2 := by linarith only [p,q]
  exact ⟨mul_nonneg b y, by
    linarith only [mul_le_mul_of_nonneg_left z b,sq_nonneg (m.b-1)]⟩

theorem fixed_limit {b : Box} {a h d e t : ℝ}
    (s : Band22.fixed b) (loc : contains b a h d e t)
    (pt : 0<t) (l : a^2+h^2≤1) (u : (a-1)^2+h^2≤1) :
    trial^4*h^2 < (1/2:ℝ)^2*(d^2+e^2+t^2) := by
  obtain ⟨w,R,S,o,pw,f,labels⟩ := s
  have w1 : w≤1 := by
    apply (f.trans (Band22.available loc)).trans
    exact max_le (by simpa using span o 1 0 (by norm_num))
      (max_le (span o a h l) (span o (a-1) h u))
  obtain ⟨m,g,M,k,tk,z⟩ := labels 1 (by norm_num) (1/2) (1/2) (by norm_num) le_rfl (by norm_num) le_rfl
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
  obtain ⟨lb,ub⟩ := half g
  have h0 := mul_le_mul (pow_le_pow_left₀ (mul_pos pw pt).le
      (show w*t≤t by simpa using mul_le_mul_of_nonneg_right w1 pt.le) 2)
      (pow_le_pow_left₀ lb ub 2) (sq_nonneg _) (sq_nonneg _)
  have d0 := mul_le_mul_of_nonneg_right (area.trans h0)
    (show 0≤d^2+e^2+t^2 by positivity)
  have l0 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) tk 2)
    (sq_nonneg (h*t))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [l0,v,d0]


theorem barrier {b : Box} {a h d e t : ℝ}
    (s : Band22.adaptive b ∨ Band22.fixed b) (loc : contains b a h d e t)
    (pt : 0<t) (l : a^2+h^2≤1) (u : (a-1)^2+h^2≤1) :
    4*trial^4*h^2 < d^2+e^2+t^2 := by
  rcases s with ⟨n,p,k⟩|k
  · let i : Fin n := ⟨n-1,by omega⟩
    have w : i.val+1=n := by unfold i;simp;omega
    have z := necessary w (k i) loc pt l u
    have v := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0≤rate n by unfold rate;positivity) (below n).le 2)
      (show 0≤d^2+e^2+t^2 by positivity)
    linarith only [z,v]
  linarith only [fixed_limit k loc pt l u]

#print axioms barrier
#print axioms fixed_limit
end Five.Cap22
