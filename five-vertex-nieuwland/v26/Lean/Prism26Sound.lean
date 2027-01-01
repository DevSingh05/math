import Prism26Lift
import Need26Cell
/-! A complete binary split proof. The split may bisect any edge
of any tetrahedron. Divisibility checks ensure exact integer midpoints. -/
noncomputable section
namespace Five.Tree26
open Tetra FourVertex
set_option maxHeartbeats 6200000
set_option maxRecDepth 35000
variable {p : Node} {z : Prism26.V} {i j : Fin 4}

theorem mid (k : even p i j) :
    corners (child p i j) = Prism26.child (corners p) i j := by
  funext u a
  by_cases h : u=i
  · subst u
    simp only [corners,child,Function.comp_apply,Prism26.child,Function.update_self,
      loc,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    have eq : (2:ℤ)*((p i a+p j a)/2)=p i a+p j a := by
      have e := k a
      omega
    have r := congrArg (fun t : ℤ => (t:ℝ)) eq
    push_cast at r
    have g := size.ne'
    field_simp
    linarith only [r]
  simp only [corners,child,Function.comp_apply,Prism26.child,Function.update_of_ne h]

theorem certified (t : Tree) (ok : check p t=true)
    (mem : z ∈ convexHull ℝ (Set.range (corners p))) : Witness (goal z) 1.008 := by
  induction t generalizing p with
  | leaf v =>
    rw [check,decide_eq_true_eq] at ok
    exact placed ok mem
  | fork i j l r a b =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨e,g⟩,f⟩ := ok
    have u : even p j i := by intro k;rw [add_comm];exact e k
    have h := Prism26.split i j mem
    rw [←mid e,←mid u] at h
    exact h.elim (a g) (b f)

lemma roots (k : Fin 3) : corners (root k)=Prism26.roots k := by
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [corners,loc,root,N,H,Prism26.roots,Prism26.A,Prism26.B,Prism26.C,
      Prism26.d,Prism26.h]

theorem prism (all : ∀ k,done (root k)) {x y r : ℝ} (yl : 0≤y) (yh : y≤433/500)
    (le : y/2 ≤ 433/500*x) (ri : 433/500*x+y/2 ≤ 433/500) (rl : 0≤r) (rh : r≤1) :
    Witness (Need26.point (433/500) (x,y) r) 1.008 := by
  obtain ⟨i,m⟩ := Prism26.cover yl yh le ri rl rh
  rw [←roots] at m
  obtain ⟨t,h⟩ := all i
  have z := certified t h m
  simpa [goal,Prism26.h,Need26.point,
    sub_mul,mul_comm] using z
#print axioms certified
#print axioms prism
end Five.Tree26
