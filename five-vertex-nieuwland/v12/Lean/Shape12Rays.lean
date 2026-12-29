import Passage11

/-! Six probes modulo sign. Directions 1 through 5 approximate
18, 54, 90, 126 and 162 degrees. The horizontal direction is prescribed.
Adjacent directions cannot be blocked by the same ordered pair. -/
namespace Five.Shape12
open Tetra
set_option maxHeartbeats 10000000
set_option maxRecDepth 36000

abbrev D := Fin 6
def nx : D → ℤ := ![1,71797627193691,22039399135065,0,-22039399135065,-71797627193691]
def ny : D → ℤ := ![0,23328463218020,30334630507552,1,30334630507552,23328463218020]
def dn : D → ℤ := ![1,75492492784109,37495665379673,1,37495665379673,75492492784109]
def key : D → ℤ := ![10000000,9510566,9510566,9510566,9510566,9510566]
def next (i : D) := i+1
def turn (i : D) : ℤ := if i=5 then -1 else 1

/-- Raw normals retain integral determinants. -/
abbrev Arrow := D × Bool
def sx (a : Arrow) := if a.2 then nx a.1 else -nx a.1
def sy (a : Arrow) := if a.2 then ny a.1 else -ny a.1
def step (a : Arrow) : Arrow := (next a.1, if a.1=5 then !a.2 else a.2)
def det (a b : Arrow) : ℤ := sx a * sy b - sy a * sx b
def inside (a b : Arrow) := 0 < det a b ∧ 0 ≤ det (step a) b ∧ 0 < det a (step a)
instance (a b) : Decidable (inside a b) := by unfold inside; infer_instance

theorem sorted : ∀ a b : Arrow, a.1 ≠ b.1 → inside a b ∨ inside b a := by decide +kernel
theorem unit_data : ∀ i, 0 < dn i ∧ nx i^2+ny i^2=dn i^2 := by decide +kernel

/-- The horizontal direction uses the exact diameter. In other directions
two adjacent estimates are combined with equal weights. -/
theorem close_data : ∀ i : D, i ≠ 0 → i ≠ 5 →
    2*10000000^2*(dn i*dn (next i) + nx i*nx (next i)+ny i*ny (next i))
     < (key i + key (next i))^2*dn i*dn (next i) := by decide +kernel

noncomputable section
def ax (i : D) : ℝ := nx i / (dn i:ℝ)
def ay (i : D) : ℝ := ny i / (dn i:ℝ)
def cost (i : D) : ℝ := key i / (10000000:ℝ)
lemma dp (i : D) : (0:ℝ) < dn i := by exact_mod_cast (unit_data i).1
lemma unit (i : D) : ax i ^ 2+ay i ^ 2=1 := by
  have p := dp i
  have m : (nx i:ℝ)^2+(ny i:ℝ)^2=(dn i:ℝ)^2 := by exact_mod_cast (unit_data i).2
  unfold ax ay;field_simp; linarith
lemma cp (i : D) : 0 < cost i := by fin_cases i <;> norm_num [cost,key]
lemma det_identity (a b : Arrow) (x y : ℝ) :
    (det a b:ℝ) * ((sx (step a):ℝ)*x+sy (step a)*y) =
      (det (step a) b:ℝ)*(sx a*x+sy a*y) + (det a (step a):ℝ)*(sx b*x+sy b*y) := by
  unfold det;push_cast;ring

lemma sum_bound (i : D) (a : i≠0) (b : i≠5) :
    (ax i + ax (next i))^2 + (ay i+ay (next i))^2 < (cost i + cost (next i))^2 := by
  have d : 2*10000000^2*((dn i:ℝ)*dn (next i) + (nx i:ℝ)*nx (next i)+(ny i:ℝ)*ny (next i))
     < ((key i:ℝ) + key (next i))^2*dn i*dn (next i) := by exact_mod_cast close_data i a b
  have k : 2*(1+ax i*ax (next i)+ay i*ay (next i)) < (cost i+cost (next i))^2 := by
    have p := dp i
    have q := dp (next i)
    unfold ax ay cost
    field_simp
    linarith only [d]
  linarith only [k,unit i,unit (next i)]

lemma no_adjacent {i : D} {x y : ℝ} (h : x^2+y^2 ≤ 1)
    (a : cost i ≤ ax i*x + ay i*y)
    (b : cost (next i) ≤ (turn i:ℝ)*(ax (next i)*x + ay (next i)*y)) : False := by
  by_cases f : i=0
  · subst i
    norm_num [next,turn,ax,ay,cost,nx,ny,dn,key] at a b
    have e : x=1 := by nlinarith [sq_nonneg y]
    have z : y=0 := by nlinarith
    linarith
  by_cases g : i=5
  · subst i
    norm_num [next,turn,ax,ay,cost,nx,ny,dn,key] at a b
    have e : x= -1 := by nlinarith [sq_nonneg y]
    have z : y=0 := by nlinarith
    linarith
  simp only [turn,g,ite_false,Int.cast_one,one_mul] at b
  let u := ax i+ax (next i)
  let v := ay i+ay (next i)
  have k : cost i+cost (next i) ≤ u*x+v*y := by unfold u v;linarith only [a,b]
  have l := pow_le_pow_left₀ (add_nonneg (cp _).le (cp _).le) k 2
  have m : (u^2+v^2)*(x^2+y^2) ≤ u^2+v^2 :=
    mul_le_of_le_one_right (by positivity) h
  have n : u^2+v^2 < (cost i+cost (next i))^2 := sum_bound i f g
  linarith only [l,m,n,sq_nonneg (u*y-v*x)]
#print axioms sorted
#print axioms no_adjacent
end
end Five.Shape12
