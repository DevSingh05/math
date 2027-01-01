import Tri16Cost
/-! With a triangular opening the optimal scale is attained with two
distinct projected points on a common side. Projected ties are allowed.
The conclusion follows from four independent support constraints. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Vertex13 Real Module
set_option maxRecDepth 31000
set_option maxHeartbeats 5200000
abbrev Side := Fin 3
abbrev Index := Side × Vertex
def X (z : Vec) (a : Plane) := z 0*a.1+z 1*a.2+z 2
def Y (z : Vec) (a : Plane) := z 0*a.2-z 1*a.1+z 3
def form (n w : Plane) : Line where
  toFun z := n.1*X z w+n.2*Y z w
  map_add' a b := by simp only [X,Y,Pi.add_apply];ring
  map_smul' a b := by simp only [X,Y,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring
def rows (N : Side → Plane) (W : Vertex → Plane) (j : Index) := form (N j.1) (W j.2)
def rhs (b : Side → ℝ) (j : Index) := b j.1

variable {N : Side → Plane} {W : Vertex → Plane} {b : Side → ℝ}

def surrounds (N : Side → Plane) :=
  ∀ u v : ℝ, (∀ i, (N i).1*u+(N i).2*v≤0) → u=0 ∧ v=0

lemma bounded_rows (g : surrounds N) (e : ∃ a b, W a≠W b) : bounded (rows N W) := by
  obtain ⟨a,c,q⟩ := e
  intro z h
  by_contra! no
  have zero (i) : X z (W i)=0 ∧ Y z (W i)=0 := g _ _ (fun j => no (j,i))
  have l : 0 < ((W a).1-(W c).1)^2+((W a).2-(W c).2)^2 := by
    by_contra! w
    apply q;ext <;> nlinarith only [w,sq_nonneg ((W a).1-(W c).1),sq_nonneg ((W a).2-(W c).2)]
  have t : z 0^2+z 1^2=0 := by
    apply (mul_eq_zero.mp (show (z 0^2+z 1^2)*(((W a).1-(W c).1)^2+((W a).2-(W c).2)^2)=0 from ?_)).resolve_right l.ne'
    have s : (X z (W a)-X z (W c))^2+(Y z (W a)-Y z (W c))^2=0 := by
      rw [(zero a).1,(zero a).2,(zero c).1,(zero c).2];norm_num
    unfold X Y at s
    linarith only [s]
  have p : z 0=0 := by nlinarith only [t,sq_nonneg (z 1)]
  have u : z 1=0 := by nlinarith only [t,sq_nonneg (z 0)]
  have y := zero a
  simp [X,Y,p,u] at y
  apply h;funext i;fin_cases i
  · exact p
  · exact u
  · exact y.1
  exact y.2

def touch (N : Side → Plane) (W : Vertex → Plane) (b : Side → ℝ) (z : Vec) :=
   ∃ j a c, W a ≠ W c ∧ rows N W (j,a) z=b j ∧ rows N W (j,c) z=b j

lemma common {z : Vec} (k : ∀ v : Vec, (∀ i ∈ pins (rows N W) (rhs b) z, rows N W i v=0) → v=0) :
    touch N W b z := by
  classical
  by_contra fail
  have rep (j : Side) : ∃ a, ∀ i, (j,i) ∈ pins (rows N W) (rhs b) z → W a=W i := by
    by_cases yes : ∃ i, (j,i) ∈ pins (rows N W) (rhs b) z
    · obtain ⟨a,g⟩ := yes
      exact ⟨a,fun i p => by by_contra bad;exact fail ⟨j,a,i,bad,g,p⟩⟩
    exact ⟨0,fun i p => False.elim (yes ⟨i,p⟩)⟩
  choose a ha using rep
  let B := LinearMap.pi (fun j : Side => rows N W (j,a j))
  have hn : B.ker≠⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Vec,D,Side]
  obtain ⟨v,hv,ne⟩ := (Submodule.ne_bot_iff _).mp hn
  apply ne
  apply k
  rintro ⟨j,i⟩ p
  have m := ha j i p
  change form (N j) (W i) v=0
  rw [←m]
  exact congrFun (show B v=0 from hv) j

theorem side_contact (g : surrounds N) (e : ∃ a b, W a≠W b) {z : Vec}
    (f : room (rows N W) (rhs b) z) :
    ∃ w, room (rows N W) (rhs b) w ∧ sqr z ≤ sqr w ∧ touch N W b w := by
  obtain ⟨w,a,c,h⟩ := extreme _ _ (bounded_rows g e) f
  exact ⟨w,a,c,common h⟩
#print axioms side_contact
end Five.Tri16
