import GlobalAttempt
/-! Angle adjustment by a perpendicular displacement, followed by
normalization. The integer lower bound on length is preserved. -/
namespace Five.Rotor
open Box7 Box7.Pack Cells Atlas Spin8
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

def base (v : Rot) : Prop := 0<v.d ∧ v.p^2+v.q^2=v.d^2 ∧ v.e^2=1
instance (v) : Decidable (base v) := by unfold base;infer_instance

def adjust (v : Rot) (m t : ℤ) : Rot :=
  ⟨m*v.p-t*v.q,m*v.q+t*v.p,m*v.d,v.e⟩

def blend (L K : ℤ) (a b : Rot) : Rot :=
  ⟨L*a.p+K*b.p,L*a.q+K*b.q,L*a.d+K*b.d,a.e⟩

def good (v : Rot) : Prop := 0<v.d ∧ v.d^2 ≤ v.p^2+v.q^2 ∧ v.e^2=1

theorem safe {v : Rot} (h : base v) {m : ℤ} (p : 0<m) (t : ℤ) :
    good (adjust v m t) := by
  refine ⟨mul_pos p h.1,?_,h.2.2⟩
  simp only [adjust,mul_pow,←h.2.1]
  linarith only [mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg v.p) (sq_nonneg v.q))]

theorem mixed {v : Rot} (h : base v) {m L K : ℤ}
    (p : 0<m) (a : 0<L+K) (s t : ℤ) :
    good (blend L K (adjust v m s) (adjust v m t)) := by
  have g : blend L K (adjust v m s) (adjust v m t) =
      adjust v ((L+K)*m) (L*s+K*t) := by
    simp only [blend,adjust,Rot.mk.injEq]
    refine ⟨by ring,by ring,by ring,trivial⟩
  rw [g]
  exact safe h (mul_pos a p) _

theorem grid_fit {z : Node} {v : Rot} (ph : 0<z 1) (w : good v)
    (b : ∀ i j k, cost v z i j k (z 0) (z 1) ≤ 0) :
    Witness (geom (grid N z)) (R:ℝ) := by
  let D := Real.sqrt ((v.p:ℝ)^2+(v.q:ℝ)^2)
  have ld : (v.d:ℝ) ≤ D := Real.le_sqrt_of_sq_le (by exact_mod_cast w.2.1)
  have dp : 0 < D := lt_of_lt_of_le (by exact_mod_cast w.1) ld
  have unit : ((v.p:ℝ)/D)^2 + ((v.q:ℝ)/D)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  have sign : (v.e:ℝ)^2 = 1 := by exact_mod_cast w.2.2
  have pos : (0:ℝ)< z 1 := by exact_mod_cast ph
  apply EndView.fit unit sign (show 0 < grid N z 1 from div_pos pos (by norm_num [N]))
  intro i j k
  have yz (a : Vertex) : ix (grid N z) 1 a = (y z a:ℝ)/1000000000000 ∧
      ix (grid N z) 2 a = (t z a:ℝ)/1000000000000 := by
    fin_cases a <;> norm_num [y,t,ix,grid,data,N]
  have g := (Int.cast_le (R:=ℝ)).mpr (b i j k)
  unfold cost X Y at g
  push_cast at g
  simp only [EndView.fee,EndView.turnX,EndView.turnY,(yz i).1,(yz i).2,
    (yz j).1,(yz j).2,(yz k).1,(yz k).2]
  norm_num [grid,N,R]
  field_simp
  linarith only [g,mul_le_mul_of_nonneg_right ld pos.le]
#print axioms mixed
#print axioms grid_fit
end Five.Rotor
