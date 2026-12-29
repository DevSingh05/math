import Slices
/-! On a line parallel to a coordinate axis other than height, the
three-index fee is affine in the shape for each fixed direction.
It is also linear in the homogeneous coordinates of the direction. -/
namespace Five.Rotor
open Box7.Pack Spin8
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000

def F (v : Rot) (q : Node) (i j k : Vertex) := cost v q i j k (q 0) (q 1)

lemma with_spin (q : Node) (L K : ℤ) (a b : Rot) (e : a.e=b.e) (i j k : Vertex) :
    F (blend L K a b) q i j k = L*F a q i j k + K*F b q i j k := by
  unfold F cost X Y
  simp only [blend,e]
  ring

lemma location {q : Node} {a : Axis} {l u L K : ℤ}
    (w : (L+K)*q a=L*l+K*u) (j : Axis) :
    (L+K)*q j=L*pin a l q j+K*pin a u q j := by
  by_cases h : j=a
  · simpa [pin,h] using w
  simp only [pin,ite_eq_right h]; ring

lemma coordin {q : Node} {a : Axis} {l u L K : ℤ}
    (w : (L+K)*q a=L*l+K*u) (i : Vertex) :
    (L+K)*y q i=L*y (pin a l q) i+K*y (pin a u q) i ∧
    (L+K)*t q i=L*t (pin a l q) i+K*t (pin a u q) i := by
  fin_cases i <;> norm_num [y,t] <;> first | exact location w _ | exact ⟨location w _,location w _⟩

lemma with_shape {q : Node} {a : Axis} {l u L K : ℤ}
    (w : (L+K)*q a=L*l+K*u) (p : 1 ≠ a)
    (v : Rot) (i j k : Vertex) :
    (L+K)*F v q i j k=L*F v (pin a l q) i j k+K*F v (pin a u q) i j k := by
  have H (r : ℤ) : pin a r q 1 = q 1 := by simp [pin,p]
  by_cases s : 0=a
  · subst a
    have y0 (r : ℤ) (b : Vertex) : y (pin 0 r q) b=y q b := by fin_cases b <;> simp [pin,y]
    have t0 (r : ℤ) (b : Vertex) : t (pin 0 r q) b=t q b := by fin_cases b <;> simp [pin,t]
    unfold F cost X Y
    simp only [y0,t0,H,show ∀ r, pin 0 r q 0=r by intro; rfl]
    linear_combination 100722384 * ((-v.e*v.q)*y q i+v.e*v.p*t q i - ((-v.e*v.q)*y q j+v.e*v.p*t q j)) * w
  have A (r : ℤ) : pin a r q 0 = q 0 := by simp [pin,s]
  have X1 (b : Vertex) : (L+K)*X v q b=L*X v (pin a l q) b+K*X v (pin a u q) b := by
    unfold X
    linear_combination v.p*(coordin w b).1 + v.q*(coordin w b).2
  have Y1 (b : Vertex) : (L+K)*Y v q b=L*Y v (pin a l q) b+K*Y v (pin a u q) b := by
    unfold Y
    linear_combination (-v.e*v.q)*(coordin w b).1 + (v.e*v.p)*(coordin w b).2
  unfold F cost
  simp only [H,A]
  linear_combination 100722384*(q 1*(X1 j-X1 i)+q 0*Y1 i+(1000000000000-q 0)*Y1 j-1000000000000*Y1 k)

lemma bernstein {q : Node} {a : Axis} {l u L K : ℤ} (p : 1 ≠ a)
    (w : (L+K)*q a=L*l+K*u) (i j k : Vertex) (v z : Rot) (e : v.e=z.e) :
    (L+K)*F (blend L K v z) q i j k =
      L^2*F v (pin a l q) i j k + K^2*F z (pin a u q) i j k +
        L*K*(F v (pin a u q) i j k + F z (pin a l q) i j k) := by
  rw [with_spin q L K v z e]
  linear_combination L*(with_shape w p v i j k) + K*(with_shape w p z i j k)
#print axioms bernstein
end Five.Rotor
