import Focus18Select
/-! What remains in the center after selecting among twelve placements.
Each of the three colors is the corresponding barycentric coordinate
multiplied by the triangle altitude. -/
noncomputable section
namespace Five.Focus18
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 5300000
set_option maxRecDepth 32000
variable {a h x y u p q v X Y Z : ℝ}

def rate : ℝ := 0.47634

def Field (A B C v : ℝ) :=
    0≤A ∧ 0≤B ∧ 0≤C ∧ 0.126*v≤0.991*A ∧ 0.126*v≤0.991*B ∧ 0.126*v≤0.991*C ∧
    0.313*v≤0.4955*(A+B)+0.0895*C ∧ 0.313*v≤0.4955*(B+C)+0.0895*A ∧
    0.313*v≤0.4955*(C+A)+0.0895*B

def ready (a h x y u : ℝ) := Field (A a h x y) (B a h x y) y u

lemma receive (m : Field X Y Z v) : Room X Y Z v := by
  unfold Field at m
  rcases le_total X Y with l|l
  · left;constructor <;> linarith only [m,l]
  right;constructor <;> linarith only [m,l]

lemma forward (m : Field X Y Z v) : Field Y Z X v := by
  unfold Field at *
  split_ands <;> linarith only [m]

def narrow (a h x y u : ℝ) := A a h x y<rate*u ∧ B a h x y<rate*u ∧ y<rate*u

lemma moving (f : ready a h p q v) (z : ¬narrow a h x y u) : Routes a h x y u p q v := by
  rw [narrow] at z
  by_cases t : A a h x y < rate*u
  · by_cases w : B a h x y < rate*u
    · exact Or.inl ⟨le_of_not_gt (fun k => z ⟨t,w,k⟩),receive f⟩
    exact Or.inr (Or.inr ⟨le_of_not_gt w,receive (forward (forward f))⟩)
  exact Or.inr (Or.inl ⟨le_of_not_gt t,receive (forward f)⟩)

lemma precise (e : Base a h) (pu : 0<u) (pv : 0<v) (f : ready a h x y u) (g : ready a h p q v) :
    Covered a h x y u p q v ↔ ¬(narrow a h x y u ∧ narrow a h p q v) := by
  constructor
  · rintro ⟨_,_,_,w⟩ ⟨k,r⟩
    rcases w with ⟨_,w⟩|⟨_,w⟩
    · rcases w with w|w|w
      · exact k.2.2.not_ge w.1
      · exact k.1.not_ge w.1
      exact k.2.1.not_ge w.1
    rcases w with w|w|w
    · exact r.2.2.not_ge w.1
    · exact r.1.not_ge w.1
    exact r.2.1.not_ge w.1
  intro z
  refine ⟨e,pu,pv,?_⟩
  by_cases n : narrow a h x y u
  · exact Or.inr ⟨⟨g.1,g.2.1,g.2.2.1⟩,moving f (fun k => z ⟨n,k⟩)⟩
  exact Or.inl ⟨⟨f.1,f.2.1,f.2.2.1⟩,moving g n⟩

def middle (a h x y : ℝ) :=
  0.095≤A a h x y ∧ A a h x y≤0.49 ∧
  0.095≤B a h x y ∧ B a h x y≤0.49 ∧ 0.095≤y ∧ y≤0.49

lemma total (a h x y : ℝ) : A a h x y+B a h x y+y=h := by unfold A B;ring
lemma ample (e : Base a h) (l : middle a h x y) (hi : u≤0.72) : ready a h x y u := by
  unfold middle at l
  unfold ready Field
  split_ands <;> linarith only [e.floor,total a h x y,l,hi]

lemma heights (e : Base a h) (g : narrow a h x y u) : h < 3*rate*u ∧ 0.60405<u := by
  unfold narrow rate at g
  unfold rate
  constructor <;> linarith only [e.floor,g,total a h x y]

lemma strip (w : narrow a h x y u) (r : narrow a h p q v) :
    |rate*(u-v)+A a h p q-A a h x y|+
    |rate*(u-v)+B a h p q-B a h x y|+
    |rate*(u-v)+q-y| < 3*rate*(u+v)-2*h := by
  have j (A B : ℝ) (a : A<rate*u) (b : B<rate*v) :
      |rate*(u-v)+B-A| < rate*(u+v)-A-B := by
    rw [abs_lt];constructor <;> linarith only [a,b]
  linarith only [total a h x y,total a h p q,j _ _ w.1 r.1,j _ _ w.2.1 r.2.1,j _ _ w.2.2 r.2.2]

def disp (a h d e : ℝ) := max |h*d-a*e-(-h*d-(1-a)*e)|
    (max |h*d-a*e-e| |-h*d-(1-a)*e-e|)

theorem spread (w : narrow a h x y u) (r : narrow a h p q v) :
    disp a h (p-x) (q-y) < 3*rate*(u+v)-2*h := by
  have t := strip w r
  have l := abs_le.mp (le_refl |rate*(u-v)+A a h p q-A a h x y|)
  have k := abs_le.mp (le_refl |rate*(u-v)+B a h p q-B a h x y|)
  have m := abs_le.mp (le_refl |rate*(u-v)+q-y|)
  simp only [A,B] at t l k
  simp only [disp,max_lt_iff,abs_lt]
  split_ands <;> linarith only [t,l,k,m]

#print axioms precise
#print axioms ample
#print axioms heights
#print axioms strip
#print axioms spread
end Five.Focus18
