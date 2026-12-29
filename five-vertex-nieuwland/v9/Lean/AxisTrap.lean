import AreaChange

/-! A rounded member of the previous residual. Its large transverse
triangle rules out a whole cone of moving views, however the host is
oriented. All coordinates are in diameter-one units. -/
namespace Five.Shadow9
open Tetra Tetra.Expansion FourVertex Box7 Box7.Pack Cells
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000

def z : Node := ![500000000000,450000000000,500000000000,-225000000000,
  380000000000,500000000000,-225000000000,-380000000000]
def pt := gridQ 1000000000000 z
def dif (i j : Vertex) (k : Fin 3) := pt j k-pt i k
def blade (i j k : Vertex) : Fin 3 → ℚ :=
  let a := dif i j
  let b := dif i k
  ![a 1*b 2 - a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]
def sqr (v : Fin 3 → ℚ) := v 0^2 + v 1^2 + v 2^2

theorem computed :
    (∀ i j, sqr (dif i j) ≤ 1) ∧
    (∀ i j k, sqr (blade i j k) ≤ 0.513^2) ∧
    (∀ j, blade 2 3 4 j = (![0.513,0,0]: Fin 3 → ℚ) j) := by
  decide +kernel

noncomputable section
def center := geom (grid 1000000000000 z)
lemma value (i : Vertex) (k : Fin 3) : (pt i k:ℝ) = center i k := by
  rw [center,←gridQ_cast]
  fin_cases k <;> rfl

lemma diam (i j : Vertex) : dist (center i) (center j) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs,one_pow]
  have u := (Rat.cast_le (K:=ℝ)).mpr (computed.1 j i)
  unfold sqr dif at u
  push_cast at u; simp only [value] at u; exact u

lemma exact_vec (i j k : Vertex) : vec center i j k = embed (blade i j k) := by
  ext t;fin_cases t <;> simp [vec,wedge,embed,blade,dif,value]

lemma cap (i j k : Vertex) : ‖vec center i j k‖ ≤ 0.513 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [exact_vec,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have u := (Rat.cast_le (K:=ℝ)).mpr (computed.2.1 i j k)
  unfold sqr at u
  norm_num [embed] at u ⊢;exact u

lemma eq_axis : vec center 2 3 4 = !₂[0.513,0,0] := by
  rw [exact_vec,show blade 2 3 4 = (![0.513,0,0]:Fin 3 → ℚ) from funext computed.2.2]
  norm_num [embed]

theorem forced {Q : Solid} (d : dist Q center ≤ 0.0005)
    {s : ℝ} (big : 1.0072 ≤ s) {a b c f : Space} {t : Plane}
    (h : Ortho2 a b) (g : Ortho2 c f)
    (inc : ∀ i, s • shot c f (Q i)+t ∈ panel Q a b) :
    |wedge c f 0| < 0.995 :=
  exclusion d diam cap eq_axis big h g inc

theorem impossible {Q : Solid} (d : dist Q center ≤ 0.0005)
    {s : ℝ} (big : 1.0072 ≤ s) {a b c f : Space} {t : Plane}
    (h : Ortho2 a b) (g : Ortho2 c f) (c0 : c 0=0) (f0 : f 0=0) :
    ¬ ∀ i, s • shot c f (Q i)+t ∈ panel Q a b := by
  intro inc
  have m := forced d big h g inc
  have u := unit g
  have j : ‖wedge c f‖^2 = |wedge c f 0|^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,wedge,c0,f0]
  rw [u] at j
  nlinarith only [j,m,abs_nonneg (wedge c f 0)]
#print axioms forced
#print axioms impossible
end
end Five.Shadow9
