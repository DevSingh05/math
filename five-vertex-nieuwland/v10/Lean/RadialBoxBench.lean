import RadialBox
/-! An integer certificate for each sample from the previous search.
The low eight base-10¹⁴ digits encode integer coordinates offset by 10¹².
The ninth digit is the common multiplier on squared lengths times 10¹². -/
namespace Five.RadialBox.Bench
open Cells Box7 Box7.Pack Stress Tetra
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000

def limb (b i : ℕ) := (b / 10^(14*i)) % 10^14

def sample (b : ℕ) : Node := fun i => (limb b i.val : ℤ) - 1000000000000

def points (b : ℕ) : Vertex → Fin 3 → ℤ :=
  let q := sample b
  ![![0,0,0],![1000000000000,0,0],![q 0,q 1,0],![q 2,q 3,q 4],![q 5,q 6,q 7]]

def num (b : ℕ) (i : Index) : ℤ :=
  let v := points b (labeling (first i))
  let w := points b (labeling (second i))
  (v 0-w 0)^2 + (v 1-w 1)^2 + (v 2-w 2)^2

def goal (i : Index) : ℤ :=
  if i.1 = 0 then 18*10^36 else 6*10^36+3*15805414679065^2*10^10

def valid (b : ℕ) : Prop :=
  0 < limb b 8 ∧ limb b 8 ≤ 30000000000000 ∧
  ∀ i, |(limb b 8:ℤ)*num b i-goal i| ≤ 200026*10^28

instance (b : ℕ) : Decidable (valid b) := by unfold valid;infer_instance

def check (b : ℕ) : Bool := decide (valid b)

noncomputable section
def center (b : ℕ) := geom (grid 1000000000000 (sample b))

private theorem point_eq (b : ℕ) (i : Vertex) (k : Fin 3) :
    center b i k = (points b i k:ℝ)/1000000000000 := by
  fin_cases i <;> fin_cases k <;> norm_num [center,points,geom,grid,data]

private theorem num_eq (b : ℕ) (i : Index) :
    measured (center b) labeling i = (num b i:ℝ)/10^24 := by
  rw [measured,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs,point_eq,num]
  push_cast
  ring

private theorem goal_eq (i : Index) : (target i:ℝ) = (goal i:ℝ)/10^36 := by
  unfold target goal
  split_ifs <;> norm_num

theorem error (b : ℕ) (h : valid b) (i : Index) :
    |((limb b 8:ℝ)/10^12)*measured (center b) labeling i-(target i:ℝ)| ≤ 0.00200026 := by
  have t : |(limb b 8:ℝ)*(num b i:ℝ)-(goal i:ℝ)| ≤ 200026*10^28 := by
    exact_mod_cast h.2.2 i
  rw [num_eq,goal_eq,abs_le]
  constructor <;> linarith only [abs_le.mp t]

private theorem change_bound {a b z y : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (p : 0 < z) (u : z ≤ 30) (w : y ≤ 18)
    (k : |z*a^2-y| ≤ 0.00200026) (d : |a-b| ≤ 0.0000000108) :
    |z*b^2-y| ≤ (tolerance:ℝ) := by
  have f := mul_le_mul u (show z*a^2 ≤ 18.00200026 by linarith only [w,abs_le.mp k])
    (by positivity) (by norm_num : (0:ℝ) ≤ 30)
  have ax : z*a ≤ 23.3 := by nlinarith only [f,sq_nonneg (z*a-23.3)]
  have bx : z*b ≤ 23.300001 := by
    linarith only [ax,mul_le_mul_of_nonneg_left (abs_le.mp d).1 p.le,u]
  have e : |z*a^2-z*b^2| ≤ 46.600001*0.0000000108 := by
    rw [←mul_sub,sq_sub_sq,←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg p.le (add_nonneg pa pb))]
    exact mul_le_mul (by linarith only [ax,bx]) d (abs_nonneg _) (by norm_num)
  norm_num only [tolerance,Rat.cast_ofScientific]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp e]

theorem covered {b : ℕ} (ok : check b = true)
    {P : Solid} (d : dist (center b) P ≤ 0.0000000054) : rigid P := by
  have h : valid b := of_decide_eq_true ok
  have a : 0 < (limb b 8 : ℝ) := by exact_mod_cast h.1
  have e : (limb b 8 : ℝ) ≤ 30000000000000 := by exact_mod_cast h.2.1
  let z := (limb b 8:ℝ)/10^12
  have p : 0 < z := by unfold z; positivity
  have u : z ≤ 30 := by unfold z;linarith only [e]
  apply classify (σ:=labeling) p
  intro i
  have w : (target i:ℝ) ≤ 18 := by unfold target;split_ifs <;> norm_num
  apply change_bound dist_nonneg dist_nonneg p u w (error b h i)
  let X := center b
  let j := labeling (first i)
  let l := labeling (second i)
  have r (k : Vertex) : dist (X k) (P k) ≤ 0.0000000054 := (dist_le_pi_dist _ _ k).trans d
  have t := dist_triangle (X j) (P j) (P l)
  have v := dist_triangle (P j) (X j) (X l)
  have c := dist_triangle (P j) (X l) (P l)
  have f := dist_triangle (X j) (P l) (X l)
  rw [dist_comm (P j) (X j)] at v
  rw [dist_comm (P l) (X l)] at f
  change |dist (X j) (X l)-dist (P j) (P l)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [t,v,c,f,r j,r l]
#print axioms covered
end
end Five.RadialBox.Bench
