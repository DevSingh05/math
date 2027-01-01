import Tube26
import Arms26
import Need26Motion
/-! Success at a common scale with a shape-dependent choice of
frames versus the exact threshold with one pair for the family. -/
noncomputable section
namespace Five.Family26
open Tetra FourVertex Tetra.Expansion Real
open Need26 (fits inside point)
open Oblique14 (family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 31000

def uniform (h s : ℝ) :=
  ∃ A B C D : Space, Ortho2 A B ∧ Ortho2 C D ∧
  ∀ (J : Plane) (r : ℝ), inside h J → 0<r → r<1 → fits (point h J r) A B C D s

theorem shared {h : ℝ} (p : 0<h) (k : h^2≤3/4) :
    IsGreatest {s | uniform h s} 1 := by
  constructor
  · have o := (Weights24.frames 1).1
    exact ⟨_,_,_,_,o,o,fun _ _ _ _ _ => Need26.unit_fit _ _ _⟩
  rintro s ⟨A,B,C,D,f,g,y⟩
  apply (Need26.minimax p k).2
  intro ε l u
  refine ⟨A,B,C,D,f,g,y _ _ ?_ (by norm_num) (by norm_num),?_⟩
  · simp only [inside,Need26.middle]
    split_ands <;>linarith
  exact fun i => y _ _ (Need26.inner p l u.le i) l u

theorem paths (i : Fin 3) {z : ℝ} (lo : 0≤z) (hi : z≤1) :
    Need26.sample (Ribbon26.shape i z) ∧ Witness (Ribbon26.shape i z) 1.014 := by
  have e : Ribbon26.shape i z =
      point (433/500) (Need26.J (433/500) (1-255*z/256) i) (1/2-127*z/256) := by
    fin_cases i <;> simp [Ribbon26.shape,Ribbon26.x,Ribbon26.y,Need26.J,Need26.middle,
      Need26.equator,point] <;> ring_nf
  refine ⟨?_,Ribbon26.moving i lo hi⟩
  rw [e]
  exact Need26.same_arm i lo hi

variable {a h x y u p q v : ℝ}
theorem gain (all : ∀ i, Tree26.done (Tree26.root i))
    (c : Chord15.Cross a h x y u p q v)
    (m : Tube26.Window a h (p-x) (q-y) (u+v)) :
    Origin.scale < number (hull (family a h x y u p q v)) := by
  obtain ⟨α,β,r,g,k,l,j,e⟩ := Grid16.product c
  rw [←e]
  exact Tube26.improve all m g k ⟨l.le,j.le⟩

theorem equilateral (all : ∀ i, Tree26.done (Tree26.root i))
    {J : Plane} {r : ℝ} (g : inside (√3/2) J) (l : 0<r) (k : r<1) :
    Origin.scale < number (hull (point (√3/2) J r)) := by
  have h : (√3/2)^2≤3/4 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)];norm_num
  apply gain all (Need26.real_cross h g l k)
  rw [sub_self,sub_self,show r*(√3/2)+(1-r)*(√3/2)=√3/2 by ring]
  exact Tube26.regular
#print axioms shared
#print axioms paths
#print axioms gain
#print axioms equilateral
end Five.Family26
