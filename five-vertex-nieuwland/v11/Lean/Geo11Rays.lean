import FrontierAttempt
/-! Rotate seven probe directions with a longest residual. The eighth
probe is the residual itself and has a higher blocking threshold. -/
noncomputable section
namespace Five.Geo11
open Rod Rod.Triple Rod.Seven Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000

abbrev Index := Fin 8
def param : Index → ℤ := ![0,11267,34992,62834,100000,159149,285784,887525]
def Px (i : Index) := 10000000000-(param i)^2
def Py (i : Index) := 200000*param i
def Pz (i : Index) := 10000000000+(param i)^2
theorem check : ∀ i, 0 < Pz i ∧ Px i ^ 2+Py i ^ 2=Pz i ^2 ∧
    (i ≠ 0 → (100000*Px i)^2 ≤ (97495*Pz i)^2) ∧
    ∀ j, i ≠ 0 → j ≠ 0 → i ≠ j →
      (1000*(Px i * Px j+Py i * Py j))^2 ≤ (901*(Pz i * Pz j))^2 := by decide +kernel

def a (i : Index) : ℝ := Px i / (Pz i:ℝ)
def b (i : Index) : ℝ := Py i / (Pz i:ℝ)
def price (i : Index) : ℝ := if i = 0 then 0.9999999999 else 0.975
def U (u v : ℝ) (i : Index) := u*a i-v*b i
def V (u v : ℝ) (i : Index) := v*a i+u*b i

lemma unit (i : Index) : a i ^ 2 + b i ^ 2 = 1 := by
  have hz : 0 < (Pz i:ℝ) := by exact_mod_cast (check i).1
  have eq : (Px i:ℝ)^2+(Py i:ℝ)^2=(Pz i:ℝ)^2 := by exact_mod_cast (check i).2.1
  unfold a b;field_simp;linarith

lemma small {i : Index} (ne : i≠0) : |a i| ≤ 0.97495 := by
  have hz : 0 < (Pz i:ℝ) := by exact_mod_cast (check i).1
  have eq : (100000*(Px i:ℝ))^2 ≤ (97495*(Pz i:ℝ))^2 := by exact_mod_cast (check i).2.2.1 ne
  have m := sq_le_sq.mp eq
  rw [abs_of_pos (by positivity : 0 < (97495*(Pz i:ℝ)))] at m
  rw [abs_le] at m
  unfold a;rw [abs_le];constructor <;> field_simp <;> linarith

lemma spaced {i j : Index} (fi : i ≠ 0) (fj : j ≠ 0) (ne : i ≠ j) :
    |a i * a j+b i * b j| ≤ 0.901 := by
  have hi : 0 < (Pz i:ℝ) := by exact_mod_cast (check i).1
  have hj : 0 < (Pz j:ℝ) := by exact_mod_cast (check j).1
  have m : (1000*((Px i:ℝ)*Px j+(Py i:ℝ)*Py j))^2 ≤
      (901*((Pz i:ℝ)*Pz j))^2 := by exact_mod_cast (check i).2.2.2 j fi fj ne
  have k := sq_le_sq.mp m
  rw [abs_of_pos (by positivity : 0 < (901 * ((Pz i:ℝ)*Pz j)))] at k
  unfold a b
  rw [abs_le] at k ⊢
  constructor <;> field_simp <;> linarith

lemma near_axis {i : Index} (fi : i≠0) {x y : ℝ}
    (xy : x^2+y^2 ≤ 1) (big : 0.9999999999 < |x|) :
    |a i*x+b i*y| ≤ 0.975 := by
  have hx : |x| ≤ 1 := by apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [sq_nonneg y]
  have hy : |y| ≤ 0.00005 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have g := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.9999999999) big.le 2
    rw [sq_abs] at g ⊢;linarith
  have hb : |b i| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one;rw [sq_abs];linarith [unit i,sq_nonneg (a i)]
  apply (abs_add_le _ _).trans;rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (small fi) hx (abs_nonneg _) (by norm_num),
    mul_le_mul hb hy (abs_nonneg _) (by norm_num)]

lemma blocked {i j : Index} {x y : ℝ} (xy : x^2+y^2 ≤ 1)
    (hi : price i < |a i*x+b i*y|) (hj : price j < |a j*x+b j*y|) : i=j := by
  by_contra ne
  by_cases fi : i=0
  · subst i
    norm_num [price,a,b,Px,Py,Pz,param] at hi
    exact (near_axis (Ne.symm ne) xy (by norm_num;exact hi)).not_gt (by simpa [price,Ne.symm ne] using hj)
  by_cases fj : j=0
  · subst j
    norm_num [price,a,b,Px,Py,Pz,param] at hj
    exact (near_axis ne xy (by norm_num;exact hj)).not_gt (by simpa [price,ne] using hi)
  simp [price,fi,fj] at hi hj
  have bound {r s : ℝ} (small : r^2+s^2 ≤ 3.802) : |r*x+s*y| < 1.95 := by
    have hh : (r^2+s^2)*(x^2+y^2) ≤ 3.802 :=
      (mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ r^2+s^2)).trans (by simpa)
    rw [abs_lt];constructor <;> nlinarith [sq_nonneg (r*y-s*x)]
  obtain ⟨l,r⟩ := abs_le.mp (spaced fi fj ne)
  have ha := abs_lt.mp (bound (r:=a i+a j) (s:=b i+b j)
    (by linarith only [r,unit i,unit j]))
  have hb := abs_lt.mp (bound (r:=a i-a j) (s:=b i-b j)
    (by linarith only [l,unit i,unit j]))
  rcases le_abs.mp hi.le with p|p <;> rcases le_abs.mp hj.le with q|q <;>
    linarith only [ha.1,ha.2,hb.1,hb.2,p,q]

lemma rot {u v : ℝ} (g : u^2+v^2=1) (i : Index) : U u v i ^ 2+V u v i ^ 2=1 := by
  unfold U V
  linear_combination (a i ^ 2+b i ^ 2)*g + unit i

lemma lock {u v D x y : ℝ} (uv : u^2+v^2=1) (dp : 0 < D) (xy : x^2+y^2 ≤ D^2)
    {i j : Index} (hi : price i*D < |U u v i*x+V u v i*y|)
    (hj : price j*D < |U u v j*x+V u v j*y|) : i=j := by
  have e (k : Index) : a k*((u*x+v*y)/D)+b k*((u*y-v*x)/D) =
      (U u v k*x+V u v k*y)/D := by unfold U V;ring
  apply blocked (x:=(u*x+v*y)/D) (y:=(u*y-v*x)/D)
  · rw [div_pow,div_pow,←add_div,div_le_one (by positivity)]
    linear_combination (x^2+y^2)*uv+xy
  · rw [e,abs_div,abs_of_pos dp,lt_div_iff₀ dp];exact hi
  rw [e,abs_div,abs_of_pos dp,lt_div_iff₀ dp];exact hj

#print axioms lock
end Five.Geo11
