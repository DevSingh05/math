import Passage17
/-! A quadratic test for all permutations of the three equatorial
vertices. Side indices refer to the opposite vertex. -/
noncomputable section
namespace Five.Gram18
open Real
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

abbrev Tri := Fin 3 → ℝ
abbrev Order := Equiv.Perm (Fin 3)
def edge (a h : ℝ) : Tri := ![(a-1)^2+h^2,a^2+h^2,1]
def dot (a h d e : ℝ) : Tri := ![(a-1)*d+h*e,a*d+h*e,d]
def residual (L g : Tri) (k S : ℝ) (σ : Order) : Tri :=
  fun i => S*(L (σ i)-k*L i)+k*(g i)^2

def extra (L g : Tri) (S : ℝ) (σ : Order) (i : Fin 3) :=
  (L i-L (σ i))*g i^2 - S*(L i-L (σ i))^2/2

def form (z : Tri) := (∑ i,z i)^2 - 2*∑ i,z i^2
def good (z : Tri) := 0 < ∑ i,z i ∧ 0 < form z

lemma shape (a h d e k v : ℝ) :
    form (fun i => v*edge a h i+k*(dot a h d e i)^2) =
      4*h^2*v*(v+k*(d^2+e^2)) := by
  simp [form,edge,dot,Fin.sum_univ_three];ring

lemma trace (L g : Tri) (k S : ℝ) (σ : Order) :
    (∑ i,residual L g k S σ i) = S*(1-k)*(∑ i,L i)+k*∑ i,g i^2 := by
  simp only [residual,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
    Equiv.sum_comp σ L]
  ring

lemma energy (L g : Tri) (k S : ℝ) (σ : Order) :
    form (residual L g k S σ) = form (fun i => S*(1-k)*L i+k*g i^2) +
      4*k*S*∑ i, extra L g S σ i := by
  have diff : ∀ i, residual L g k S σ i ^2 =
      (S*(1-k)*L i+k*g i^2)^2 + (1-k)*S^2*((L (σ i))^2-L i^2) -
        2*k*S*extra L g S σ i := by
    intro i;unfold residual extra;ring
  have eq := Equiv.sum_comp σ (fun i => L i^2)
  unfold form
  rw [trace]
  simp only [diff,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,eq]
  ring

def qualifies (a h d e t k : ℝ) (σ : Order) : Prop :=
  let L := edge a h
  let g := dot a h d e
  let S := Grid16.length2 d e t
  (k-1)*S*(∑ i,L i) < k*(∑ i,g i^2) ∧
    (k-1)*h^2*(S-k*t^2)<k*(∑ i,extra L g S σ i)

theorem works {a h d e t k : ℝ} {σ : Order} (pt : 0<t)
    (q : qualifies a h d e t k σ) :
    good (residual (edge a h) (dot a h d e) k (Grid16.length2 d e t) σ) := by
  obtain ⟨x,y⟩ := q
  constructor
  · rw [trace];linarith only [x]
  rw [energy,shape]
  have p : 0<Grid16.length2 d e t := by unfold Grid16.length2;positivity
  have z := mul_lt_mul_of_pos_left y p
  unfold Grid16.length2 at z ⊢
  linarith only [z]

lemma positive {z : Tri} (h : good z) {x y : ℝ} (ne : x≠0 ∨ y≠0) :
    0 < z 2*x^2 + (z 2+z 1-z 0)*x*y + z 1*y^2 := by
  obtain ⟨p,t⟩ := h
  simp only [form,Fin.sum_univ_three] at p t
  have f : 0<z 2 := by
    by_contra! q
    linarith only [t,mul_nonpos_of_nonneg_of_nonpos p.le q,sq_nonneg (z 2),sq_nonneg (z 1-z 0)]
  rcases eq_or_ne y 0 with e|e
  · rw [e,show (0:ℝ)^2=0 by norm_num,mul_zero,mul_zero,add_zero,add_zero]
    exact mul_pos f (sq_pos_of_ne_zero (ne.resolve_right (not_not.mpr e)))
  have a := mul_pos t (sq_pos_of_ne_zero e)
  apply pos_of_mul_pos_right _ f.le
  linarith only [a,sq_nonneg (2*z 2*x+(z 2+z 1-z 0)*y)]
#print axioms works
#print axioms positive
end Five.Gram18
