import Std

/-!
Arithmetic checks for the quantitative tetrahedron neighborhood.
The finite comparisons use rationals. The symbolic lemmas below hold in
every linearly ordered commutative ring. The accompanying modules specialize these
lemmas to real coordinates and supply the geometric hypotheses.
-/
open Lean.Grind Std
namespace Near
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 3000000
/-- Rational endpoint checks from the proof. In each comparison the decimals
are exact rationals. No values obtained from floating-point search enter. -/
theorem bounds :
    let d : Rat := 1/50
    let a : Rat := 1 - d
    let M : Rat := 1.011
    let b : Rat := 0.151
    let c : Rat := 0.988
    let w : Rat := 0.978
    let o : Rat := 1.03
    let v : Rat := 0.722
    let B : Rat := 1.23
    let lo : Rat := 14142135/10000000
    let hi : Rat := 14142136/10000000
    let t₀ : Rat := 0.171
    let t₁ : Rat := 0.172
    lo^2 < 2 ∧ 2 < hi^2 ∧ t₀ < 3-2*hi ∧ 3-2*lo < t₁ ∧
    (1.014:Rat)^2 < 6*(3-2*hi) ∧ 6*(3-2*lo) < (1.015:Rat)^2 ∧
    a = 0.98 ∧ 3/4-2*d = 0.71 ∧ (1+a)/(2*a) ≤ M ∧
    w^2 < a^2-4*(M*d)^2 ∧ (2+(M^2-1)*d)/(2*w) ≤ o ∧
    (0.65:Rat)^2 < 3*a^2/4-1/4-(M*d)^2-(o*d)^2 ∧ 1/2+d < v^2 ∧
    0.104 < t₀-10*d/3 ∧ t₁+2*M < 10/3 ∧
    (1.17:Rat)^2*(3/4) < (1.014:Rat)^2 ∧ (1.015:Rat)^2 < B^2*a^2*0.71 ∧
    c^2 < 1-b^2 ∧ 1/2+o*d ≤ 0.521 ∧ 0.65*c > 0.521*b ∧
    1.17*(w/2-2*o*d^2)-2*t₁*v > 0.322 ∧
    (2*max (M/a) (B*v)+2*t₁*o)*d < 0.0484 ∧ 0.0484 < 0.322*b ∧
    0 < (t₀-10*d/3)*w*c - 2*M*d*(1-w*c) - B*(1/2+d)*b ∧
    (0:Rat) < 1/3-85*d/12-50*d^2/3 ∧ 1-t₀ < 0.83 ∧
    (1:Rat)/4 < 10/3-1-0.83*5/2 ∧ B*(1+o) < 2.50 := by
  decide +kernel

theorem residual_disk (W C S d : R) (hw : 49 ≤ 50*W)
    (d₀ : 0 ≤ d) (d₁ : 50*d ≤ 1) (c₀ : 0 ≤ C)
    (c₁ : 4*C ≤ 4*W-d) (s₀ : -5*d ≤ 2*S) (s₁ : 2*S ≤ 5*d) :
    C^2 + S^2 ≤ W^2 := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ 4*W-d-4*C by grind) (show 0 ≤ 4*W-d+4*C by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ 5*d-2*S by grind) (show 0 ≤ 5*d+2*S by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ 8*W-101*d by grind) d₀
  grind

theorem cauchy (W C S c b : R) (h : C^2+S^2 ≤ W^2) (hw : 0 < W)
    (unit : c^2+b^2=1) : C*c+S*b ≤ W := by
  have h₁ := OrderedRing.sq_nonneg (a := C-W*c)
  have h₂ := OrderedRing.sq_nonneg (a := S-W*b)
  have h₃ := congrArg (fun x => W^2*x) unit
  have h₄ : W*(C*c+S*b) ≤ W*W := by grind
  apply Classical.byContradiction; intro ht
  have h₅ := OrderedRing.mul_lt_mul_of_pos_left (show W < C*c+S*b by grind) hw
  grind

theorem tilt (q t r z d : R) (hq : q^2=6*t) (hp : q^2=1+t^2)
    (hr : r^2=1+z^2) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : 3*t-10*d ≤ 3*z) (qr : 0 ≤ q*r) :
    q*q*(9-5*d) ≤ 9*q*r := by
  have h₁ := OrderedRing.sq_nonneg (a:=z-t)
  have h₂ := congrArg (fun x=>x*r^2) hp
  have h₃ := congrArg (fun x=>(1+t^2)*x) hr
  have h₄ : (1+t*z)^2 ≤ (q*r)^2 := by grind
  have h₅ := OrderedRing.mul_nonneg ht hz
  have h₆ : 1+t*z ≤ q*r := by
    apply Classical.byContradiction; intro hu
    have h₇ := OrderedRing.mul_pos (show 0<1+t*z-q*r by grind) (show 0<1+t*z+q*r by grind)
    grind
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left h ht
  have h₉ := congrArg (fun x=>x*d) hq
  grind

/-- The two selected side residuals suffice after balancing and the sign check.
Here A and J are the two horizontal offsets from the triangle center line,
y and v the two heights divided by host height, and a the plug base length. -/
theorem triangle (W C S c b d a A J y v : R)
    (hw : 49 ≤ 50*W) (d₀ : 0 ≤ d) (d₁ : 50*d ≤ 1) (c₀ : 0 ≤ C)
    (c₁ : 4*C ≤ 4*W-d) (s₀ : -5*d ≤ 2*S) (s₁ : 2*S ≤ 5*d)
    (unit : c^2+b^2=1) (ha : 0 < a)
    (side₁ : A+J ≤ J-A) (side₂ : -(A+J) ≤ J-A)
    (equal : -2*A+y-1=2*J+v-1)
    (mean : a*(-2*A+y-1) = C*c+S*b-W) :
    -2*A+y ≤ 1 ∧ 2*A+y ≤ 1 ∧ -2*J+v ≤ 1 ∧ 2*J+v ≤ 1 := by
  have h := residual_disk W C S d hw d₀ d₁ c₀ c₁ s₀ s₁
  have h₁ := cauchy W C S c b h (by grind) unit
  have h₂ : -2*A+y-1 ≤ 0 := by
    apply Classical.byContradiction
    intro hx
    have h₃ := OrderedRing.mul_pos ha (show 0 < -2*A+y-1 by grind)
    grind
  grind

/-- Polynomial identity used to bound the ratio of the plug height to
the host height. The coefficient check above handles its sign on [0,1/50]. -/
theorem ratio_identity {K : Type u} [CommRing K] (d : K) :
    (2+5*d)^2*(3-8*d) - 12*(1+2*d) = d*(4-85*d-200*d^2) := by
  grind

#print axioms bounds
#print axioms triangle
#print axioms tilt
#print axioms ratio_identity

theorem cancel₀ (L X : R) (h : 0 < L) (zero : X*L=0) : X=0 := by
  by_cases u : X > 0
  · have h1 := OrderedRing.mul_pos u h
    grind
  · by_cases v : X < 0
    · have h2 := OrderedRing.mul_pos (show 0 < -X by grind) h
      grind
    · grind

theorem roll (P Q K T b c : R)
    (hp : P^2 < K^2) (hk : 0 < K) (ht : 0 ≤ T)
    (sq : T^2 = K^2 + Q^2 - P^2)
    (bb : b*(K^2+Q^2)=P*K+Q*T)
    (cc : c*(K^2+Q^2)=K*T-P*Q) :
    P+Q*c-K*b = 0 ∧ b^2+c^2 = 1 ∧ 0 < c := by
  have k2 := OrderedRing.mul_pos hk hk
  have nz : 0 < K^2+Q^2 := by have := OrderedRing.sq_nonneg (a := Q); grind
  have bal : P+Q*c-K*b=0 := by
    apply cancel₀ (K^2+Q^2) _ nz
    have h₁ := congrArg (fun m=>m*K) bb
    have h₂ := congrArg (fun m=>m*Q) cc
    grind
  have circle : b^2+c^2-1=0 := by
    apply cancel₀ ((K^2+Q^2)*(K^2+Q^2)) _ (OrderedRing.mul_pos nz nz)
    have h₁ := congrArg (fun m=>m^2) bb
    have h₂ := congrArg (fun m=>m^2) cc
    have h₃ := congrArg (fun m=>m*(K^2+Q^2)) sq
    grind
  have h₁ := OrderedRing.mul_pos (show 0 < K^2-P^2 by grind) nz
  have h₂ := congrArg (fun m=>m*K^2) sq
  have h₃ : (P*Q)^2 < (K*T)^2 := by grind
  have h₄ : P*Q < K*T := by
    have h₅ := OrderedRing.mul_nonneg (show 0≤K by grind) ht
    apply Classical.byContradiction
    intro hh
    have h₆ := OrderedRing.mul_nonneg (show 0 ≤ P*Q-K*T by grind) (show 0 ≤ P*Q+K*T by grind)
    grind
  have hc : 0 < c := by
    apply Classical.byContradiction
    intro hh
    have h₅ := OrderedRing.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ K^2+Q^2 by grind)
    grind
  grind
/-- A line meets the upper unit semicircle with a quantitatively small roll. -/
theorem smallRoll (P Q K T b c : R)
    (kp : 322 ≤ 1000*K)
    (pp : -484 ≤ 10000*P) (pu : 10000*P ≤ 484)
    (pl : -484 ≤ 10000*(P+Q)) (ph : 10000*(P+Q) ≤ 484)
    (ht : 0 ≤ T) (sq : T^2 = K^2 + Q^2 - P^2)
    (bb : b*(K^2+Q^2)=P*K+Q*T)
    (cc : c*(K^2+Q^2)=K*T-P*Q) :
    P+Q*c-K*b = 0 ∧ b^2+c^2 = 1 ∧ 988 < 1000*c ∧
     -151 < 1000*b ∧ 1000*b < 151 := by
  have hp := OrderedRing.mul_pos (show 0<K-P by grind) (show 0<K+P by grind)
  obtain ⟨hb,hn,hc⟩ := roll P Q K T b c (by grind) (by grind) ht sq bb cc
  have hc' : c ≤ 1 := by
    have h := OrderedRing.sq_nonneg (a:=b)
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_pos (show 0<c-1 by grind) (show 0<c+1 by grind)
    grind
  have h1 := OrderedRing.mul_nonneg (show 0≤1-c by grind) (show 0≤484+10000*P by grind)
  have h2 := OrderedRing.mul_nonneg (show 0≤1-c by grind) (show 0≤484-10000*P by grind)
  have h3 := OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤484+10000*(P+Q) by grind)
  have h4 := OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤484-10000*(P+Q) by grind)
  have hl : -151 < 1000*b := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_nonneg (show 0 ≤ 1000*K-322 by grind) (show 0 ≤ -b by grind)
    grind
  have hu : 1000*b < 151 := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_nonneg (show 0 ≤ 1000*K-322 by grind) (show 0 ≤ b by grind)
    grind
  have hl' : 988 < 1000*c := by
    have h5 := OrderedRing.mul_pos (show 0<151-1000*b by grind) (show 0<151+1000*b by grind)
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_nonneg (show 0≤988-1000*c by grind) (show 0≤988+1000*c by grind)
    grind
  exact ⟨hb,hn,hl',hl,hu⟩
#print axioms smallRoll
end Near
