import Retain24
/-! A family at a prescribed scale greater than one. The two
orthonormal views exchange both pairs of endpoints after scaling
and translation. The fifth point stays in the opening. -/
noncomputable section
namespace Five.Turn24
open Tetra FourVertex Tetra.Expansion Real
open Oblique14 (family)
open scoped RealInnerProductSpace
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

def c (s : ℝ) := 1/s^2
def k (s : ℝ) := √(1-c s^2)
def T (s : ℝ) := 3*(1+c s)/(5*s*k s)
def P (s : ℝ) : Solid :=
  family (1/2) (1/(10*s^2)) (1/2+3/(10*s)) (-2/(5*s)) (T s/2)
    (1/2-3/(10*s)) (2/(5*s)) (T s/2)

def A : Space := !₂[1,0,0]
def B : Space := !₂[0,1,0]
def U (s : ℝ) : Space := !₂[-3*c s/5,-4/5,-3*k s/5]
def V (s : ℝ) : Space := !₂[4*c s/5,-3/5,4*k s/5]
def W (s : ℝ) : Plane := (1/2+3/(10*s),-2/(5*s))
def D (s : ℝ) : Plane := (-3/(5*s),4/(5*s))
def H (s : ℝ) := Stack23.vertices (1/2) (1/(10*s^2)) (W s) (D s)
def Y (s : ℝ) (i : Vertex) := shot (U s) (V s) (P s i)
def shift (s : ℝ) : Plane := ((1/2,0):Plane)-(1/2:ℝ) • D s

variable {s : ℝ}

lemma radicand (p : 1<s) : 0<1-c s^2 := by
  have h : 1<s^2 := by nlinarith only [p,sq_nonneg (s-1)]
  have l : 0<c s := by unfold c;positivity
  have u : c s<1 := (div_lt_one (by linarith : 0<s^2)).mpr h
  nlinarith only [l,u,mul_pos l (sub_pos.mpr u)]

lemma root_pos (p : 1<s) : 0<k s := Real.sqrt_pos.mpr (radicand p)

lemma depth_pos (p : 1<s) : 0<T s := by
  have hs : 0<s := zero_lt_one.trans p
  have h := root_pos p
  unfold T c
  positivity

theorem full (p : 1<s) : Meter.Full (P s) := by
  have hs : 0<s := zero_lt_one.trans p
  exact Oblique14.full (by positivity) (half_pos (depth_pos p))

theorem host : Ortho2 A B := by
  norm_num only [Ortho2,A,B,Five.triple];norm_num

theorem plug (p : 1<s) : Ortho2 (U s) (V s) := by
  have h : k s^2=1-c s^2 := Real.sq_sqrt (radicand p).le
  norm_num only [Ortho2,U,V,Five.triple]
  split_ands <;> linarith only [h]

theorem projected (s : ℝ) : ∀ i, shot A B (P s i)=H s i := by
  intro i
  simp only [shot,Shadow9.dot]
  fin_cases i <;> ext <;> norm_num [A,B,P,H,W,D,family,Stack23.vertices]
  all_goals by_cases e : s=0
  all_goals first | (rw [e];norm_num) | (field_simp;ring)

theorem turned (p : 1<s) : ∀ i, s • Y s i+shift s =
    ![H s 3,H s 4,(1/2-2/(25*s),-3/(50*s)),H s 1,H s 0] i := by
  have hs : 0<s := zero_lt_one.trans p
  have hk := root_pos p
  intro i
  fin_cases i <;> ext <;> norm_num [Y,shot,Shadow9.dot,P,U,V,family,shift,D,H,W,
    Stack23.vertices,T,c]
  all_goals field_simp
  all_goals ring
theorem extreme (p : 1<s) : Passage5.Extreme (P s) := by
  have hs : 0<s := zero_lt_one.trans p
  have hT := depth_pos p
  let N : Vertex → Space :=
    ![-A,A,!₂[0,5*s*T s,-4],!₂[0,0,-1],!₂[0,0,1]]
  let f := fun i => innerₗ Space (N i)
  let R : Vertex → ℝ := ![-1/10,9/10,0,0,0]
  have small : 3/(10*s)<(4:ℝ)/10 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [p])
  have pos : 0<3/(10*s) := by positivity
  have sep (i : Vertex) : R i < f i (P s i) := by
    change _ < ⟪N i,P s i⟫
    simp only [Shadow9.dot]
    fin_cases i <;> norm_num [A,N,R,P,family]
    all_goals positivity
  have other (i j : Vertex) (k : j≠i) : f i (P s j) ≤ R i := by
    change ⟪N i,P s j⟫ ≤ _
    simp only [Shadow9.dot]
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [A,N,R,P,family]
    all_goals first | linarith only [small,pos,hT] | (field_simp;linarith only [p,hT])
  intro i hi
  have z : convexHull ℝ (Set.range (P s ∘ i.succAbove)) ⊆ {x | f i x ≤ R i} := by
    apply convexHull_min _ (convex_halfSpace_le (f i).isLinear _)
    rintro _ ⟨j,rfl⟩
    exact other i _ (Fin.succAbove_ne i j)
  exact (not_le_of_gt (sep i)) (z hi)
#print axioms extreme
#print axioms full
#print axioms host
#print axioms plug
#print axioms projected
#print axioms turned
end Five.Turn24
