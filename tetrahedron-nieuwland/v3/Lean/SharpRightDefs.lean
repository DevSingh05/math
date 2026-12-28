import Basic

noncomputable section
namespace SharpRight
open Real

/-- Squared source lengths iF,jF,lF,ij,il,jl and target lengths pF,op.
    The first target spoke oF has unit length. -/
structure Data where
  t : ℝ
  r : ℝ
  v : ℝ
  h : ℝ
  k : ℝ
  n : ℝ
  R : ℝ
  p : ℝ

namespace Data
variable (x : Data)

def z : ℝ := (x.t + x.r - x.h)/2
def P : ℝ := (x.t + x.v - x.k)/(2*√x.t)
def L : ℝ := √(x.h - ((x.t-x.r+x.h)/2)^2/x.t)
def Q : ℝ := ((x.h+x.k-x.n)/2 - ((x.t-x.r+x.h)/2)*((x.t-x.v+x.k)/2)/x.t)/x.L
def Z : ℝ := √(x.k - ((x.t-x.v+x.k)/2)^2/x.t - x.Q^2)
def B : ℝ := 1 + x.R - x.p
def J : ℝ := √(4*x.p - (1-x.R+x.p)^2)
def alpha (W : ℝ) : ℝ := x.z/x.t - W*x.L/√x.t
def beta (W : ℝ) : ℝ := 2*x.Z*√(1+W^2)/(x.J*√x.t)
def Y (W : ℝ) : ℝ := x.P - x.Q*W - x.Z*(x.B/x.J)*√(1+W^2)
end Data

structure Good (s : ℝ) (x : Data) (strict : Prop) : Prop where
  ts : 0 < x.t
  ls : 0 < x.L
  zs : 0 < x.Z
  js : 0 < x.J
  ss : 0 < s
  witness : ∃ W : ℝ, 0 ≤ W ∧ 0 ≤ x.alpha W ∧ x.alpha W ≤ 1 ∧
    0 ≤ x.beta W ∧ x.beta W ≤ 1 ∧ x.Y W = 0 ∧
    s^2*x.t ≤ 1+W^2 ∧ (strict → s^2*x.t < 1+W^2)

def scale (m a : ℝ) : ℝ := √(4/(4-m)) + a/20

end SharpRight
