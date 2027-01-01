import Prism26Ball
import Prism26Sound
/-! An eight-coordinate box. The crossing and the height split
range over their full closed intervals. A small change in the active
coordinates gives a uniform bound on the displacement of each vertex. -/
noncomputable section
namespace Five.Tube26
open Tetra FourVertex Real Grid16
open Oblique14 (family)
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000

structure Window (a h d e t : ℝ) : Prop where
  base : |a-1/2| ≤ 0.000028
  altitude : |h-433/500| ≤ 0.000028
  first : |d| ≤ 0.000010
  second : |e| ≤ 0.000010
  total : |t-433/500| ≤ 0.000038

def base (α β : ℝ) : Plane := (crossing (1/2) α β,433/500*β)

variable {a h d e t α β r : ℝ}

lemma net {x y s w m n : ℝ} (b : unit β) (p : unit s)
    (l : |x-y|≤m) (q : |w|≤n) :
    |(x-y)*β+s*w| ≤ m+n :=
  (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul,abs_of_nonneg b.1];exact (mul_le_of_le_one_right (abs_nonneg _) b.2).trans l)
    (by rw [abs_mul,abs_of_nonneg p.1];exact (mul_le_of_le_one_left (abs_nonneg _) p.2).trans q))

lemma vert (g : Window a h d e t) (u : unit r) :
    |r*t-r*(433/500)|≤0.000038 := by
  rw [←mul_sub,abs_mul,abs_of_nonneg u.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) u.2).trans g.total

lemma price (g : Window a h d e t) (b : unit β) (u : unit r) (α : ℝ) :
    Halo.neighborhood (Need26.point (433/500) (base α β) r)
      (point a h d e t α β r) 0.000038 := by
  have k : unit (1-r) := ⟨sub_nonneg.mpr u.2,by linarith only [u.1]⟩
  have n := net b u g.base (show |-d|≤0.000010 by rw [abs_neg];exact g.first)
  have m := net b u g.altitude (show |-e|≤0.000010 by rw [abs_neg];exact g.second)
  have x := net b k g.base g.first
  have y := net b k g.altitude g.second
  have f := vert g u
  have w := vert g k
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Need26.point,base,point,crossing,family] <;>
    rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp n,abs_le.mp m,abs_le.mp x,abs_le.mp y,abs_le.mp f,abs_le.mp w,
      abs_le.mp g.base,abs_le.mp g.altitude]

lemma near (g : Window a h d e t) (b : unit β) (u : unit r) (α : ℝ) :
    dist (point a h d e t α β r) (Need26.point (433/500) (base α β) r) ≤ 0.00006668 := by
  apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤0.00006668)).mpr
  intro i
  rw [dist_eq_norm]
  exact (Halo.radius (price g b u α) (by norm_num) i).trans (by norm_num)

lemma feasible (l : unit α) (b : unit β) :
    0≤(base α β).2 ∧ (base α β).2≤433/500 ∧
    (base α β).2/2≤433/500*(base α β).1 ∧
    433/500*(base α β).1+(base α β).2/2≤433/500 := by
  simp only [base,crossing]
  split_ands <;> linarith only [b.1,b.2,mul_nonneg (sub_nonneg.mpr b.2) l.1,
    mul_le_of_le_one_right (sub_nonneg.mpr b.2) l.2]

theorem improve (all : ∀ i,Tree26.done (Tree26.root i)) (g : Window a h d e t)
    (l : unit α) (b : unit β) (u : unit r) :
    Origin.scale < number (hull (point a h d e t α β r)) := by
  obtain ⟨f,j,k,x⟩ := feasible l b
  apply Prism26Ball.transfer_strong _ _ _ (near g b u α)
  have z := Tree26.prism all f j k x u.1 u.2
  apply Five.lower _ (by norm_num : (0:ℝ)<1.008) z
  exact Radial.full (by norm_num : (0:ℝ)<433/2500) (Prism26Ball.prism _ _)

theorem regular : Window (1/2) (√3/2) 0 0 (√3/2) := by
  have g : 0.866025≤√3/2 ∧ √3/2≤0.866026 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  constructor <;> norm_num <;> rw [abs_le] <;> constructor <;>linarith
#print axioms near
#print axioms improve
#print axioms regular
end Five.Tube26
