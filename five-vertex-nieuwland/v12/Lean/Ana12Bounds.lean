import Ana12Pose

/-! Distinct shape classes may have very different heights.
The pole sent towards the base can move by half the radius.
The other pole is controlled by two independent linear supports. -/
noncomputable section
namespace Five.Ana12
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000

def T : ℝ := Real.sqrt 3
lemma t_sq : T^2=3 := Real.sq_sqrt (by norm_num)
lemma tlo : (1.73205:ℝ) ≤ T := by
  apply Real.le_sqrt_of_sq_le
  norm_num
lemma thi : T ≤ (1.73206:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  norm_num

def l1 := L+T*K
def l2 := L-T*K
def m1 := M-T*J
def m2 := M+T*J
theorem bounds :
    0 ≤ l1 ∧ l1 ≤ 1 ∧ 0 ≤ l2 ∧ l2 ≤ 0.822 ∧
    0 ≤ m1 ∧ m1 ≤ 0.242 ∧ 0 ≤ m2 ∧ m2 ≤ 0.6186 := by
  norm_num [l1,l2,m1,m2,K,L,J,M,d,S,c,s]
  split_ands <;> linarith only [tlo,thi]

def admissible (x y z : ℝ) : Prop :=
  0 ≤ Y (y+1/2) z ∧
  Y (y+1/2) z+T*X x (y+1/2) z ≤ 3/2 ∧
  Y (y+1/2) z-T*X x (y+1/2) z ≤ 3/2

lemma cauchy {u v x y r f : ℝ} (r0 : 0 ≤ r) (f0 : 0 ≤ f)
    (uv : u^2+v^2≤r^2) (xy : x^2+y^2≤f^2) : x*u+y*v ≤ f*r := by
  apply le_of_sq_le_sq _ (mul_nonneg f0 r0)
  have h := mul_le_mul xy uv (by positivity) (sq_nonneg f)
  nlinarith only [h,sq_nonneg (x*v-y*u)]

lemma project {x y z r : ℝ} (r0 : 0 ≤ r) (rad : x^2+y^2≤r^2)
    (bottom : 0 ≤ Y (y+1/2) z)
    (right : l1/2+m1*z+2*r ≤ 3/2)
    (left0 : l2/2+m2*z+1.918*r ≤ 3/2) : admissible x y z := by
  have hi : T^2+l1^2 ≤ (2:ℝ)^2 := by
    nlinarith only [t_sq,bounds.1,bounds.2.1]
  have lo : (-T)^2+l2^2 ≤ (1.918:ℝ)^2 := by
    nlinarith only [t_sq,bounds.2.2.1,bounds.2.2.2.1]
  have p := cauchy r0 (by norm_num) rad hi
  have q := cauchy r0 (by norm_num) rad lo
  refine ⟨bottom,?_,?_⟩
  · unfold l1 m1 at right
    unfold l1 at p
    unfold X Y
    linarith only [p,right]
  unfold l2 m2 at left0
  unfold l2 at q
  unfold X Y
  linarith only [q,left0]

lemma down {x y r h : ℝ} (r0 : 0 ≤ r) (rad : x^2+y^2 ≤ r^2)
    (r1 : r ≤ 1/2) (h0 : 0 ≤ h) (h1 : h ≤ 1.0595*(1+r)) (hy : r/2 ≤ y) :
    admissible x y (-h) := by
  obtain ⟨_,a,_,b,c0,_,d0,_⟩ := bounds
  apply project r0 rad
  · norm_num [Y,L,M,S,s,c]
    linarith only [hy,h1,r0]
  · linarith only [a,mul_nonneg c0 h0,r1]
  linarith only [b,mul_nonneg d0 h0,r1]

lemma above {x y r h : ℝ} (r0 : 0 ≤ r) (rad : x^2+y^2 ≤ r^2)
    (r1 : r ≤ 1/2) (h0 : 0 ≤ h)
    (h1 : 2*r+0.242*h ≤ 1) (h2 : 1.918*r+0.6186*h ≤ 1.089) :
    admissible x y h := by
  have y0 := (abs_le.mp (le_of_sq_le_sq (a:=|y|) (by rw [sq_abs];linarith [sq_nonneg x]) r0)).1
  obtain ⟨_,a,_,b,_,d0,_,e0⟩ := bounds
  apply project r0 rad
  · norm_num [Y,L,M,S,s,c]
    linarith only [y0,h0,r1]
  · linarith only [a,mul_le_mul_of_nonneg_right d0 h0,h1]
  linarith only [b,mul_le_mul_of_nonneg_right e0 h0,h2]

def allowed (p q : ℝ) := p=1 ∧ q=0 ∨ p= -1/2 ∧ q=T/2 ∨ p= -1/2 ∧ q= -T/2

lemma choose_side {x y r : ℝ} (rad : x^2+y^2=r^2) :
    ∃ p q : ℝ, allowed p q ∧ r/2 ≤ q*x+p*y := by
  by_cases a : r/2 ≤ 0*x+1*y
  · exact ⟨1,0,Or.inl ⟨rfl,rfl⟩,a⟩
  by_cases b : r/2 ≤ T/2*x+ -1/2*y
  · exact ⟨-1/2,T/2,Or.inr (Or.inl ⟨rfl,rfl⟩),b⟩
  refine ⟨-1/2,-T/2,Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
  by_contra! c0
  have l : 0 < r+y-T*x := by linarith
  have u : 0 < r+y+T*x := by linarith
  have z : 0 < (r+y)*(r-2*y) := mul_pos (by linarith) (by linarith)
  have D := congrArg (fun v : ℝ => v*x^2) t_sq
  linarith only [D,mul_pos l u,z,rad]
#print axioms choose_side
#print axioms down
#print axioms above
end Five.Ana12
