import RollFinite
/-! An exact list of at most 3 · 5 · 4 directions for each choice of
oriented moving plane and triangle. The translation is unrestricted. -/
noncomputable section
namespace Five.Roll11
open Tetra FourVertex Tetra.Expansion EndView
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

def rx (U V : Val) (p q : ℝ) : Val := fun i => p*U i+q*V i
def ry (U V : Val) (p q : ℝ) : Val := fun i => p*V i-q*U i

def normals (a h : ℝ) (U V : Val) : Fan :=
  ![fun i => (a*V i-h*U i,-a*U i-h*V i),
    fun i => ((1-a)*V i+h*U i,-(1-a)*U i+h*V i),
    fun i => (-V i,U i)]

lemma identity (a h : ℝ) (U V : Val) (p q : ℝ) (i j k : Vertex) :
    charge (normals a h U V) p q i j k = fee a h (rx U V p q) (ry U V p q) i j k := by
  simp [normals,charge,run,fee,rx,ry]
  ring

lemma nonzero {a h : ℝ} {U V : Val} (ph : 0<h)
    (neq : ∃ i j, U i ≠ U j ∨ V i ≠ V j) : positive (normals a h U V) := by
  intro p q u
  by_contra! bad
  simp_rw [identity,fee] at bad
  have same (i j) : ry U V p q i = ry U V p q j := by
    linarith only [bad i i j,bad j j i]
  have other (i j) : rx U V p q i = rx U V p q j := by
    have g := bad i j i
    have k := bad j i j
    rw [same i j] at g k
    apply mul_left_cancel₀ ph.ne'
    linarith only [g,k]
  obtain ⟨i,j,r⟩ := neq
  have l := same i j
  have m := other i j
  unfold rx at m
  unfold ry at l
  rcases r with r|r
  · apply r
    linear_combination p*m-q*l-(U i-U j)*u
  apply r
  linear_combination q*m+p*l-(V i-V j)*u

def placement (a h s : ℝ) (U V : Val) :=
  ∃ p q : ℝ, p^2+q^2=1 ∧ ∃ t w : ℝ, ∀ i,
    0 ≤ s*ry U V p q i+w ∧ a*(s*ry U V p q i+w) ≤ h*(s*rx U V p q i+t) ∧
    h*(s*rx U V p q i+t)+(1-a)*(s*ry U V p q i+w) ≤ h

theorem exact_test {a h s : ℝ} {U V : Val} (ph : 0 < h) (ps : 0 < s)
    (neq : ∃ i j, U i ≠ U j ∨ V i ≠ V j) :
    placement a h s U V ↔ finiteTest (normals a h U V) (h/s) := by
  rw [←finite_iff (nonzero ph neq) (div_nonneg ph.le ps.le)]
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  rw [←EndView.shift ph]
  unfold clears budget
  simp only [identity,le_div_iff₀ ps,mul_comm s]

theorem tilted {P : Solid} {A B C D : Space} {a h s : ℝ} {U V : Val}
    (host : Ortho2 A B) (plug : Ortho2 C D)
    (o : ((0,0):Plane) ∈ panel P A B) (e : ((1,0):Plane) ∈ panel P A B)
    (f : (a,h) ∈ panel P A B) (ph : 0 < h) (ps : 0 < s)
    (eq : ∀ i, shot C D (P i) = (U i,V i))
    (neq : ∃ i j, U i ≠ U j ∨ V i ≠ V j)
    (k : finiteTest (normals a h U V) (h/s)) : Witness P s := by
  obtain ⟨p,q,u,t⟩ := (exact_test ph ps neq).mpr k
  obtain ⟨m,n,b⟩ := plug
  have b' : ⟪D,C⟫=0 := by rw [real_inner_comm,b]
  have v : Ortho2 (p • C+q • D) (p • D-q • C) := by
    simp only [Ortho2,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,m,n,b,b']
    constructor
    · linarith only [u]
    constructor
    · linarith only [u]
    ring
  apply EndView.apply_shift host v o e f ph _ ((EndView.shift ph).mpr t)
  intro i
  have l : ⟪C,P i⟫ = U i := congrArg Prod.fst (eq i)
  have r : ⟪D,P i⟫ = V i := congrArg Prod.snd (eq i)
  simp only [shot,rx,ry,inner_add_left,inner_sub_left,real_inner_smul_left,l,r]
#print axioms exact_test
#print axioms tilted
end Five.Roll11
