import Slide23
/-! The same support test for any direction of the segment.
Cycle the sides and, if necessary, reverse the segment. -/
noncomputable section
namespace Five.Cycle23
open Tetra Real Hinge23
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

def pay (A : Data) (x : ℝ) (w : Data) := peak (fun i => A i-x*w i)
def feasible (A B C : Data) (x y z h : ℝ) :=
  ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ∃ w : Data, legal t w ∧
    pay A x w+pay B y w+pay C z w ≤ h*(1-t)

def face (A B C : Data) (x y z h : ℝ) :=
  0<x ∧ y≤0 ∧ z≤0 ∧
  Hinge23.valid A B C (-y/x) (-z/x) x h (least A B C (-y/x) (-z/x) x h)

def forward (A B C : Data) (x y z h : ℝ) :=
  face A B C x y z h ∨ face B C A y z x h ∨ face C A B z x y h

def check (A B C : Data) (x y z h : ℝ) :=
  (x=0 ∧ y=0 ∧ z=0 ∧ peak A+peak B+peak C≤h) ∨
    forward A B C x y z h ∨ forward A B C (-x) (-y) (-z) h

variable {A B C : Data} {x y z h t : ℝ}
lemma rotate (m : feasible A B C x y z h) : feasible B C A y z x h := by
  obtain ⟨u,l,r,w,k,f⟩ := m
  exact ⟨u,l,r,w,k,by linarith only [f]⟩

lemma reflect (m : feasible A B C x y z h) (b : x+y+z=0) :
    feasible A B C (-x) (-y) (-z) h := by
  obtain ⟨u,l,r,w,k,f⟩ := m
  let q : Data := fun i => u-w i
  have e (D : Data) (a : ℝ) : pay D (-a) q ≤ pay D a w+a*u := by
    apply below
    intro i
    have g : D i-a*w i≤pay D a w := atMost (fun j => D j-a*w j) i
    dsimp only [q];linarith only [g]
  refine ⟨u,l,r,q,fun i => ⟨sub_nonneg.mpr (k i).2,sub_le_self _ (k i).1⟩,?_⟩
  linarith only [e A x,e B y,e C z,f,congrArg (fun v => v*u) b]

lemma orient (p : 0<x) (j : y≤0) (k : z≤0) (b : x+y+z=0) :
    feasible A B C x y z h ↔ face A B C x y z h := by
  have py := div_nonneg (neg_nonneg.mpr j) p.le
  have pz := div_nonneg (neg_nonneg.mpr k) p.le
  have total : -y/x + -z/x = 1 := by field_simp;linarith only [b]
  rw [face,←Hinge23.decision p.le py pz total]
  constructor
  · rintro ⟨t,l,r,w,g,e⟩
    refine ⟨p,j,k,t,l,r,fun i => x*w i,fun i =>
      ⟨mul_nonneg p.le (g i).1,mul_le_mul_of_nonneg_left (g i).2 p.le⟩,?_⟩
    have f (a : ℝ) (i) : -a/x*(x*w i) = -(a*w i) := by field_simp
    simpa only [charge,pay,f,sub_eq_add_neg] using e
  rintro ⟨_,_,_,t,l,r,w,g,e⟩
  refine ⟨t,l,r,fun i => w i/x,fun i => ⟨div_nonneg (g i).1 p.le,
    (div_le_iff₀ p).mpr (by rw [mul_comm];exact (g i).2)⟩,?_⟩
  have f (a : ℝ) (i) : -(a*(w i/x)) = -a/x*w i := by ring
  simp only [pay,mul_div_cancel₀ _ p.ne',sub_eq_add_neg,f]
  exact e

lemma sound (s : forward A B C x y z h) (b : x+y+z=0) : feasible A B C x y z h := by
  rcases s with f|f|f
  · exact (orient f.1 f.2.1 f.2.2.1 b).mpr f
  · exact rotate (rotate ((orient f.1 f.2.1 f.2.2.1 (by linarith only [b])).mpr f))
  exact rotate ((orient f.1 f.2.1 f.2.2.1 (by linarith only [b])).mpr f)

lemma accept (f : feasible A B C x y z h) (b : x+y+z=0)
    (p : (0<x ∧ y≤0 ∧ z≤0) ∨ (0<y ∧ z≤0 ∧ x≤0) ∨ (0<z ∧ x≤0 ∧ y≤0)) :
    forward A B C x y z h := by
  rcases p with l|l|l
  · exact .inl ((orient l.1 l.2.1 l.2.2 b).mp f)
  · exact .inr (.inl ((orient l.1 l.2.1 l.2.2 (by linarith only [b])).mp (rotate f)))
  exact .inr (.inr ((orient l.1 l.2.1 l.2.2 (by linarith only [b])).mp (rotate (rotate f))))

lemma signs (b : x+y+z=0) :
    (x=0 ∧ y=0 ∧ z=0) ∨
    ((0<x ∧ y≤0 ∧ z≤0) ∨ (0<y ∧ z≤0 ∧ x≤0) ∨ (0<z ∧ x≤0 ∧ y≤0)) ∨
    ((0< -x ∧ -y≤0 ∧ -z≤0) ∨ (0< -y ∧ -z≤0 ∧ -x≤0) ∨ (0< -z ∧ -x≤0 ∧ -y≤0)) := by
  grind

theorem criterion (b : x+y+z=0) (ph : 0<h) :
    feasible A B C x y z h ↔ check A B C x y z h := by
  have n : -x + -y + -z=0 := by linarith
  constructor
  · intro f
    rcases signs b with ⟨rfl,rfl,rfl⟩|g|g
    · obtain ⟨u,l,r,w,k,d⟩ := f
      simp only [pay,zero_mul,sub_zero] at d
      exact .inl ⟨rfl,rfl,rfl,by linarith only [d,mul_nonneg ph.le l]⟩
    · exact .inr (.inl (accept f b g))
    exact .inr (.inr (accept (reflect f b) n g))
  rintro (⟨rfl,rfl,rfl,l⟩|e|e)
  · exact ⟨0,le_rfl,zero_le_one,fun _ => 0,fun _ => ⟨le_rfl,le_rfl⟩,
      by simpa only [pay,zero_mul,sub_zero,mul_one] using l⟩
  · exact sound e b
  simpa only [neg_neg] using reflect (sound e n) n
#print axioms criterion
end Five.Cycle23
