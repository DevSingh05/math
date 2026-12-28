import SpikeInterpolation

noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def form (m : ℝ) (a b : Tri ℝ) :=
  (4-m)*((6-2*m)*dot3 a b + (m-2)*(sum3 a*sum3 b))

def entry (m : ℝ) (a b : Tri ℝ) (diag : Bool) :=
  form m a b - 64*(if diag then (6-2*m)+(m-2) else m-2)

def realData (m : ℝ) (A : Net ℝ) : Six ℝ :=
  ⟨entry m A.x A.x true,entry m A.y A.y true,entry m A.z A.z true,
    entry m A.y A.z false,entry m A.z A.x false,entry m A.x A.y false⟩

def scaled (W : I → Row) := columns (fun i j => 4*W i j)
def residual (m : ℝ) (W : I → Row) := realData m (scaled W)
def geometry (m : ℝ) (t : Pattern) (x y : ℝ) :=
  forms (residual m (chart t x y))

def degreeOK (m : ℝ) (t : Pattern) :=
  biquadratic (fun x y => (geometry m t x y).x) ∧
  biquadratic (fun x y => (geometry m t x y).y) ∧
  biquadratic (fun x y => (geometry m t x y).z)
end Tetra.Spike
