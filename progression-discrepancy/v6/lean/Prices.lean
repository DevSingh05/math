import Mathlib.Tactic

namespace StepPrices
def y : ℚ := 18013/100000
def z : ℚ := 8952363/80000000
def b : ℚ := 577351/1000000
def c : ℚ := z*9/5
def f (n : ℚ) := 1054/1000-n-c
def w (m n : ℚ) := 27*m/f n
def δ (n : ℚ) := 2*c*(189/1000)/f n
def v (m n : ℚ) :=
  ((1+w m n)*b-2/3-δ n*(1-b)/b)/(2*(w m n+1/3))
def charge (m n : ℚ) :=
  f n*(4/3)*(2/3+(w m n+1/3)*(v m n)^2)
def a₀ : ℚ := 2848/10000
def a₁ : ℚ := 335/10000
def a₂ : ℚ := 38/1000
def cost :=
  y*(800955825/100000000+134471479/100000000)/3+
  z*(4386301/1000000+124134326/100000000)/6+
  charge a₀ a₁/9+charge a₁ a₂/27+charge a₂ a₂/54

set_option maxHeartbeats 1800000
theorem endpoint (m n : ℚ) (hf : 0 < f n) (hm : 0 < m) :
    2/3-2/3*b*(1-b)-δ n*(1-b)+(w m n+1/3)*(b-v m n)^2 =
    2/3+(w m n+1/3)*(v m n)^2 := by
  have h : 0 < w m n := by unfold w; positivity
  have hb : 0 < b := by norm_num [b]
  unfold v
  field_simp
  ring

def valid (m n : ℚ) : Prop :=
  0 < f n ∧ 1 ≤ w m n ∧ 0 < δ n ∧ 0 ≤ v m n ∧ v m n ≤ b

theorem valid_rows : valid a₀ a₁ ∧ valid a₁ a₂ ∧ valid a₂ a₂ := by
  norm_num [valid,a₀,a₁,a₂,v,w,δ,f,c,z,b]

theorem mass : 2*y/3+2*z/6+f a₁/9+f a₂/27+f a₂/54 = 234920121/800000000 := by
  norm_num [y,z,f,c,a₁,a₂]

theorem total : 8768267/10000000 < cost ∧ cost < 876827/1000000 := by
  norm_num [cost,charge,a₀,a₁,a₂,v,w,δ,f,c,z,b,y]

theorem with_errors : cost+234920121/800000000/10^9 < 876827001/10^9 := by
  linarith [total.2]

#print axioms endpoint
#print axioms valid_rows
#print axioms mass
#print axioms total
#print axioms with_errors
end StepPrices
