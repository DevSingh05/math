import Mathlib

/-! Three-value dice: formal algebra used in the trace comparison, and
integer consequences at the first shifted indicator discrepancies.
Taking R to be the power series ring modulo x^(3f), e can be x^f. -/
namespace DiceCubic

section Norm
variable {R : Type*} [CommRing R]

def row (c e w b u : R) : R := c + e*(b*w + e*u)

theorem pair (e w a b u v : R) (h : e^3 = 0) :
    (e*(a*w+e*u))*(e*(b*w+e*v)) = (e*w)^2*(a*b) := by
  linear_combination (a*w*v+b*w*u+e*u*v)*h

theorem truncate (c e w a b d u v z : R) (h : e^3 = 0) :
    row c e w a u * row c e w b v * row c e w d z =
    c^2*(row c e w a u + row c e w b v + row c e w d z - 2*c)
       + c*(e*w)^2*(a*b+a*d+b*d) := by
  let X := e*(a*w+e*u)
  let Y := e*(b*w+e*v)
  let Z := e*(d*w+e*z)
  have triple : X*Y*Z=0 := by
    dsimp [X,Y,Z]
    linear_combination ((a*w+e*u)*(b*w+e*v)*(d*w+e*z))*h
  unfold row
  linear_combination triple + c*pair e w a b u v h +
    c*pair e w a d u z h + c*pair e w b d v z h

-- r,s are the first-band multipliers for the two integral flips.
-- They are (1,0) or (0,1), and (2*r*s+s*s) is binom(Tr(b),2).
theorem trace_band (c e w a b d u v z r s l m : R) (hc : IsUnit c) (h : e^3 = 0)
    (hn : row c e w a u * row c e w b v * row c e w d z =
          row c e w r l * row c e w s m * row c e w s m) :
    c * (row c e w a u + row c e w b v + row c e w d z -
         row c e w r l - 2*row c e w s m) =
      (e*w)^2*((2*r*s+s*s) - (a*b+a*d+b*d)) := by
  rw [truncate c e w a b d u v z h, truncate c e w r s s l m m h] at hn
  apply hc.mul_right_cancel
  linear_combination hn

theorem transfer (F J P Q P' Q' : R)
    (h : P*J=F*Q) (h' : P'*J=F*Q') :
    (P'*J-P*J)^2 = F*J*(P*Q+P'*Q'-2*P*Q') := by
  linear_combination (P*J)*h + ((P'-2*P)*J)*h'

theorem shifted (P Q F J y : R) :
    P*Q=y*(P*J+F*Q)-y^2*(F*J)+(P-y*F)*(Q-y*J) := by ring

end Norm

theorem adjusted_shares (a b x y l k : ℤ) (hl : a+b=3) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x-l*k=a) (hy : y-l*k=b) : 1 ≤ x-l*k ∧ x-l*k ≤ 2 ∧
    1 ≤ y-l*k ∧ y-l*k ≤ 2 := by omega

theorem cubic_coefficients (T L N : ℤ) (ht : T=1 ∨ T=2)
    (h : 2*L-T*(T-1) ≤ 4) (hn : 1 ≤ N) (hs : N ≤ L-T) :
    (T=1 ∧ L=2 ∧ N=1) ∨ (T=2 ∧ L=3 ∧ N=1) := by
  rcases ht with rfl|rfl <;> norm_num at h <;> omega

theorem late_marker (r k d i : ℕ)
    (hD : d+i ≤ 1) (hi : i=1) (hk : k=d+2*i) : k=2 := by omega

theorem late39 (r k next : ℕ) (hc : k=2) (hr : k=2 → r=1)
    (shift : next=r+1) (maximal : next ≤ 1) : False := by omega

#print axioms pair
#print axioms truncate
#print axioms trace_band
#print axioms transfer
#print axioms shifted
#print axioms adjusted_shares
#print axioms cubic_coefficients
#print axioms late_marker
#print axioms late39
end DiceCubic
