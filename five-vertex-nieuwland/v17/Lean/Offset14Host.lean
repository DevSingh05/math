import Offset14Side
noncomputable section
namespace Five.Offset14
open Tetra FourVertex Tetra.Expansion
open Ana12 (A B C T t_sq thi tlo model)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

def j := (T*r+w)/2
def k := (-r+T*w)/2
def level (p q : ℝ) := (p=w ∧ q=r) ∨ (p=j ∧ q=k) ∨ (p= -j ∧ q=k)
lemma norm {p q : ℝ} (l : level p q) : p^2+q^2=1 := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [w,r]
  all_goals unfold j k w r;linarith only [t_sq]

lemma contact {p q t : ℝ} (o : level p q) (sg : t^2=1) :
    let D : Space → ℝ := fun z => t*p*z 0+q*z 1
    (D A = r ∨ D B = r ∨ D Ana12.C = r) ∧ (D A ≤ -m ∨ D B ≤ -m ∨ D Ana12.C ≤ -m) := by
  have al : 1.7320508075 ≤ T := by apply Real.le_sqrt_of_sq_le;norm_num
  have o' : t=1 ∨ t= -1 := by
    rcases mul_eq_zero.mp (show (t-1)*(t+1)=0 by linarith) with l|l
    · left;linarith
    right;linarith
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases o' with rfl|rfl <;>
    norm_num [A,B,Ana12.C,j,k,w,r,m] <;> split_ands
  all_goals first | (left;linarith only [t_sq,al]) |
    (right;left;linarith only [t_sq,al])

lemma host {x y a u v : ℝ} (pa : 0<a) (px : 0≤x) (py : a/2 ≤ y)
    (p : x^2+y^2=a^2) (q : u^2+v^2 ≤ a^2) :
    ∃ d e, level d e ∧ covers (F x y a) (G x y a) (d*x-e*y) (d*u+e*v) := by
  have ru : |x| ≤ a := by apply le_of_sq_le_sq _ pa.le;rw [sq_abs];linarith [sq_nonneg y]
  have rv : |y| ≤ a := by apply le_of_sq_le_sq _ pa.le;rw [sq_abs];linarith [sq_nonneg x]
  have su : |u| ≤ a := by apply le_of_sq_le_sq _ pa.le;rw [sq_abs];linarith [sq_nonneg v]
  have sv : |v| ≤ a := by apply le_of_sq_le_sq _ pa.le;rw [sq_abs];linarith [sq_nonneg u]
  rcases choose pa px py p q with b|b|b
  · exact ⟨w,r,.inl ⟨rfl,rfl⟩,transfer pa.le ru rv su sv
      (by norm_num [w]) (by norm_num [r]) b⟩
  · have m1 := transfer (f:=F x y a) (g:=G x y a) pa.le ru rv su sv (d:=j) (e:=k) (p:=0.938) (q:= -0.347)
      (by unfold j r w;rw [abs_le];constructor <;>linarith only [thi,tlo])
      (by unfold k r w;rw [abs_le];constructor <;>linarith only [thi,tlo])
    refine ⟨j,k,.inr (.inl ⟨rfl,rfl⟩),m1 ?_⟩
    simpa [sub_eq_add_neg,add_comm] using b
  have m1 := transfer (f:=F x y a) (g:=G x y a) pa.le ru rv su sv (d:=-j) (e:=k) (p:= -0.938) (q:= -0.347)
    (by unfold j r w;rw [abs_le];constructor <;>linarith only [thi,tlo])
    (by unfold k r w;rw [abs_le];constructor <;>linarith only [thi,tlo])
  refine ⟨-j,k,.inr (.inr ⟨rfl,rfl⟩),m1 ?_⟩
  simpa [sub_eq_add_neg,add_comm] using b

#print axioms host
#print axioms contact
end Five.Offset14
