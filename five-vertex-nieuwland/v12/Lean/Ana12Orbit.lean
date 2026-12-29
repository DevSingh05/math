import Ana12Bounds

/-! Three choices of the shared equatorial edge. -/
noncomputable section
namespace Five.Ana12
open Tetra Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000

def E (p q : ℝ) : Space := !₂[p,-q,0]
def F (p q : ℝ) : Space := !₂[q,p,0]
def G (e : ℝ) : Space := !₂[0,0,e]

def A : Space := !₂[-T/2,-1/2,0]
def B : Space := !₂[T/2,-1/2,0]
def C : Space := !₂[0,1,0]
def a0 : Plane := (-T/2,-1/2)
def a1 : Plane := (T/2,-1/2)
def a2 : Plane := (0,1)

def mark (x y z : ℝ) := (X x (y+1/2) z,Y (y+1/2) z-1/2)
def delta : Plane := (K/2,L/2-1/2)
def wall (P : Solid) (p q : ℝ) := panel P (E p q) (F p q)
def tri (x : Plane) := x=a0 ∨ x=a1 ∨ x=a2

lemma unit {p q : ℝ} (w : allowed p q) : p^2+q^2=1 := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith only [t_sq]

lemma polar {p q : ℝ} (w : allowed p q) (x y : ℝ) :
    (p*x-q*y)^2+(q*x+p*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*(unit w)

lemma host {p q : ℝ} (w : allowed p q) : Ortho2 (E p q) (F p q) := by
  simp only [E,F,Ortho2,Five.triple]
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [unit w]

lemma ortho {p q e : ℝ} (w : allowed p q) (v : e^2=1) :
    Ortho2 (left (E p q) (F p q) (G e)) (up (F p q) (G e)) := by
  apply camera (host w)
  · simp only [E,G,Ortho2,Five.triple]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [unit w,v]
  simp [F,G,Five.triple]

lemma base {p q : ℝ} (w : allowed p q) :
    (shot (E p q) (F p q) A = a0 ∧ shot (E p q) (F p q) B = a1 ∧ shot (E p q) (F p q) C = a2) ∨
    (shot (E p q) (F p q) A = a1 ∧ shot (E p q) (F p q) B = a2 ∧ shot (E p q) (F p q) C = a0) ∨
    (shot (E p q) (F p q) A = a2 ∧ shot (E p q) (F p q) B = a0 ∧ shot (E p q) (F p q) C = a1) := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left;simp only [shot,E,F,A,B,C,Five.triple,a0,a1,a2,Prod.mk.injEq]
    split_ands <;> ring
  · right;left
    simp only [shot,E,F,A,B,C,Five.triple,a0,a1,a2,Prod.mk.injEq]
    split_ands <;> nlinarith only [t_sq]
  right;right
  simp only [shot,E,F,A,B,C,Five.triple,a0,a1,a2,Prod.mk.injEq]
  split_ands <;> nlinarith only [t_sq]

lemma panel_mem {P : Solid} {p q x y z : ℝ}
    (f : a0 ∈ wall P p q ∧ a1 ∈ wall P p q ∧ a2 ∈ wall P p q)
    (w : admissible x y z) : mark x y z ∈ wall P p q := by
  have pos : 0<T := by linarith only [tlo]
  obtain ⟨u,v,r⟩ := w
  apply triangle (convex_convexHull ℝ _) _ _ _ f.1 f.2.1 f.2.2
  · unfold area a0 a1 a2;dsimp;linarith only [pos]
  · unfold area a0 a1 mark;dsimp
    linarith only [mul_nonneg pos.le u]
  · unfold area a1 a2 mark;dsimp
    linarith only [mul_le_mul_of_nonneg_left v pos.le,
      congrArg (fun t => t * X x (y+1/2) z) t_sq]
  unfold area a2 a0 mark;dsimp
  linarith only [mul_le_mul_of_nonneg_left r pos.le,
    congrArg (fun t => t * X x (y+1/2) z) t_sq]

lemma equator {t : Plane} (h : tri t) : admissible t.1 t.2 0 := by
  rcases h with rfl|rfl|rfl
  · simp only [a0,admissible,X,Y];split_ands <;> nlinarith only [t_sq]
  · simp only [a1,admissible,X,Y];split_ands <;> nlinarith only [t_sq]
  simp only [admissible,a2,X,Y]
  obtain ⟨a,b,r,w,_⟩ := bounds
  unfold l1 at a b
  unfold l2 at r w
  constructor
  · norm_num [L,S,c]
  constructor <;> linarith only [b,w]

lemma pose (p q e : ℝ) (v : Space) :
    S • shot (left (E p q) (F p q) (G e)) (up (F p q) (G e)) v + delta =
    mark (shot (E p q) (F p q) v).1 (shot (E p q) (F p q) v).2 ⟪G e,v⟫ := by
  rw [projection]
  ext <;> simp [delta,shot,mark,X,Y] <;> ring
#print axioms panel_mem
#print axioms equator
end Five.Ana12
