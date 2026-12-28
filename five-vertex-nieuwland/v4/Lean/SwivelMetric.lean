import SwivelEnd
noncomputable section
namespace Five.Swivel
open Tetra Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

lemma scalar (x y : Space) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three];ring

lemma energy (a b : ℝ) (v : Space) :
    ⟪X a b,v⟫^2 + ⟪Y a b,v⟫^2 ≤ norm2 a b * ‖v‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  have e := mul_nonneg (show 0 ≤ norm2 a b by unfold norm2;positivity) (sq_nonneg (v 2))
  simp only [X,Y,scalar]
  change (-b*v 0+a*v 1+0*v 2)^2+(a*v 0+b*v 1+0*v 2)^2 ≤
    norm2 a b * (v 0*v 0+v 1*v 1+v 2*v 2)
  unfold norm2 at e ⊢
  linarith only [e]

def lift (a b x y : ℝ) := x • X a b + y • V a b
def first (a b x : ℝ) := x * norm2 a b
def second (a b y : ℝ) := y * norm2 a b * (1+norm2 a b)

lemma cost (a b x y : ℝ) :
    norm2 a b * (1+norm2 a b) * ‖lift a b x y‖^2 =
      (1+norm2 a b) * first a b x ^2 + second a b y ^2 := by
  rw [←real_inner_self_eq_norm_sq]
  rw [scalar]
  simp [lift,first,second,norm2,X,V]
  ring

def flatten (a b : ℝ) (p : Space) := p - p 2 • G a b

lemma coord_x (a b x y : ℝ) : ⟪X a b,flatten a b (lift a b x y)⟫ = first a b x := by
  rw [flatten,inner_sub_right,real_inner_smul_right,axis,mul_zero,sub_zero]
  simp [lift,first,norm2,X,V,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

lemma coord_y (a b x y : ℝ) : ⟪Y a b,flatten a b (lift a b x y)⟫ = second a b y := by
  simp [lift,flatten,second,norm2,X,Y,V,G,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_three]
  ring

variable {P : Solid} {I : Finset Vertex} {w z : Space} {a b m γ L H : ℝ}

lemma output {c : Space} (r : Regular P I c a b m) (p : Chord P I a b m γ w z L H) (x y : ℝ) :
    let xi := first a b x
    let yi := second a b y
    let v := cap a b m γ L H w (lift a b x y)
    ⟪X a b,v⟫ = (1+tip m)*xi - step m γ H * γ * L * yi ∧
    ⟪Y a b,v⟫ = step m γ H*H*xi+(1-(step m γ H*L+tip m))*yi := by
  dsimp only
  rw [at_axis,raw_apply,along]
  rw [←flatten]
  simp only [inner_add_right,real_inner_smul_right,coord_x,coord_y,p.alongX,p.alongY]
  unfold keep moved length
  have h := (scale r p).eq
  constructor <;> linarith only [congrArg (fun u => first a b x*u) h,congrArg (fun u => second a b y*u) h]

lemma nz {a b : ℝ} (k : 0 < norm2 a b) {x y : ℝ} (h : x≠0 ∨ y≠0) :
    first a b x≠0 ∨ second a b y≠0 := by
  rcases h with u|u
  · exact Or.inl (mul_ne_zero u k.ne')
  · exact Or.inr (mul_ne_zero (mul_ne_zero u k.ne') (by positivity))
end Five.Swivel
