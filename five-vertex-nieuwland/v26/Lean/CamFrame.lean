import Jet9
namespace Five.Cam
open Tetra Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
abbrev V (K : Type) := Fin 3 → K
abbrev Q (K : Type) := Fin 4 → K
variable {K : Type}
def twice [Add K] (v : K) := v+v
def den [Add K] [Mul K] (q : Q K) :=
  q 0*q 0+q 1*q 1+q 2*q 2+q 3*q 3
def xx [Add K] [Sub K] [Mul K] (q : Q K) : V K :=
  ![q 0*q 0+q 1*q 1-q 2*q 2-q 3*q 3,twice (q 1*q 2-q 0*q 3),twice (q 1*q 3+q 0*q 2)]
def yy [Add K] [Sub K] [Mul K] (q : Q K) : V K :=
  ![twice (q 1*q 2+q 0*q 3),q 0*q 0-q 1*q 1+q 2*q 2-q 3*q 3,twice (q 2*q 3-q 0*q 1)]
def dot [Add K] [Mul K] (p z : V K) := p 0*z 0+p 1*z 1+p 2*z 2

noncomputable section
def row (v : V ℝ) (d : ℝ) : Space := !₂[v 0/d,v 1/d,v 2/d]
lemma prod (a b : V ℝ) (d : ℝ) :
    ⟪row a d,row b d⟫ = dot a b/(d*d) := by
  simp only [row,Five.triple,dot];ring
lemma orthogonal (q : Q ℝ) (d : 0 < den q) :
    Ortho2 (row (xx q) (den q)) (row (yy q) (den q)) := by
  have a : dot (xx q) (xx q)=den q*den q := by simp [dot,xx,twice,den];ring
  have b : dot (yy q) (yy q)=den q*den q := by simp [dot,yy,twice,den];ring
  have c : dot (xx q) (yy q)=0 := by simp [dot,xx,yy,twice];ring
  simp only [Ortho2,prod,a,b,c,div_self (mul_pos d d).ne',zero_div,and_self]

variable {x : Shift}
lemma Has.twice {a : J} {p : ℝ} (u : Has x a p) : Has x (twice a) (twice p) := u.add u
def link {n : ℕ} (x : Shift) (q : Fin n → J) (f : Fin n → ℝ) := ∀ i, Has x (q i) (f i)
lemma den_link (k : cube x) {q : Q J} {f : Q ℝ} (h : link x q f) :
    Has x (den q) (den f) := by
  have e i := (h i).mul (h i) k
  exact (((e 0).add (e 1)).add (e 2)).add (e 3)
lemma xx_link (k : cube x) {q : Q J} {f : Q ℝ} (h : link x q f) :
    link x (xx q) (xx f) := by
  have e i j := (h i).mul (h j) k
  intro i;fin_cases i
  · exact (((e 0 0).add (e 1 1)).sub (e 2 2)).sub (e 3 3)
  · exact ((e 1 2).sub (e 0 3)).twice
  · exact ((e 1 3).add (e 0 2)).twice
lemma yy_link (k : cube x) {q : Q J} {f : Q ℝ} (h : link x q f) :
    link x (yy q) (yy f) := by
  have e i j := (h i).mul (h j) k
  intro i;fin_cases i
  · exact ((e 1 2).add (e 0 3)).twice
  · exact (((e 0 0).sub (e 1 1)).add (e 2 2)).sub (e 3 3)
  · exact ((e 2 3).sub (e 0 1)).twice

lemma dot_link (k : cube x) {a b : V J} {p q : V ℝ}
    (e : link x a p) (h : link x b q) : Has x (dot a b) (dot p q) := by
  have l i := (e i).mul (h i) k
  exact ((l 0).add (l 1)).add (l 2)

lemma real_dot (v : V ℝ) (d : ℝ) (X : Space) (m : ℝ) :
    dot v (fun i => m*X i) = m*d*⟪row v d,X⟫ ∨ d = 0 := by
  by_cases p : d=0
  · exact Or.inr p
  left
  simp [row,dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  field_simp


#print axioms orthogonal
end
end Five.Cam
