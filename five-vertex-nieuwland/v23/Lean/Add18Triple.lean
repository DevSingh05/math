import Add18Split
/-! Three long edges in a single projected triangle obstruct every opening,
allowing arbitrary host planes, both orientations and translations. -/
noncomputable section
namespace Five.Add18
open Tetra FourVertex Real Chord15 Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 33000

def fits (P : Solid) (s : ℝ) (c d : Space) := Ortho2 c d ∧
  ∃ a b : Space, ∃ t : Plane, Ortho2 a b ∧ ∀ i, s • shot c d (P i)+t ∈ panel P a b

def sq (c d x : Space) := ⟪c,x⟫^2+⟪d,x⟫^2
lemma pythag {a b : Space} (h : Ortho2 a b) :
    ∃ n : Space, (∀ x, sq a b x + ⟪n,x⟫^2 = ‖x‖^2) ∧ ⟪n,n⟫=1 := by
  obtain ⟨E,p,q⟩ := Tetra.Expansion.extend h
  refine ⟨E 2,?_,by simp⟩
  intro x;rw [sq,← E.sum_sq_inner_right x,Fin.sum_univ_three,p,q]

lemma close_pair {a b c d x y u v : Space} {s : ℝ} {t : Plane}
    (g : Ortho2 a b) (i : shot a b x=s • shot c d u+t)
    (j : shot a b y=s • shot c d v+t) (p : dist x y≤1) :
    s^2*sq c d (u-v) ≤ 1 := by
  obtain ⟨n,z,_⟩ := pythag g
  have m := pow_le_pow_left₀ dist_nonneg p 2
  rw [dist_eq_norm,←z,one_pow] at m
  have e : ⟪a,x-y⟫=s*⟪c,u-v⟫ := by
    have l := congrArg Prod.fst i
    have h := congrArg Prod.fst j
    simp only [shot,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at l h
    rw [inner_sub_right,inner_sub_right,l,h];ring
  have f : ⟪b,x-y⟫=s*⟪d,u-v⟫ := by
    have l := congrArg Prod.snd i
    have h := congrArg Prod.snd j
    simp only [shot,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at l h
    rw [inner_sub_right,inner_sub_right,l,h];ring
  rw [sq,e,f] at m
  unfold sq
  linarith only [m,sq_nonneg ⟪n,x-y⟫]

theorem triple {P : Solid} {s : ℝ} {c d : Space} (h : broad P) (g : fits P s c d)
    (i j k : Vertex) : s^2*sq c d (P i-P j) ≤ 1 ∨ s^2*sq c d (P i-P k) ≤ 1 ∨
      s^2*sq c d (P j-P k) ≤ 1 := by
  obtain ⟨_,a,b,t,f,u⟩ := g
  obtain ⟨x,v,xx⟩ := Contact13.lift_point P a b (u i)
  obtain ⟨y,w,yy⟩ := Contact13.lift_point P a b (u j)
  obtain ⟨z,l,zz⟩ := Contact13.lift_point P a b (u k)
  rcases pair h v w l with r|r|r
  · exact Or.inl (close_pair f xx yy r)
  · exact Or.inr (Or.inl (close_pair f xx zz r))
  exact Or.inr (Or.inr (close_pair f yy zz r))

def vertical : Space := !₂[0,0,1]

lemma compression {c d : Space} (h : Ortho2 c d) (r t : ℝ) :
    (1-sq c d vertical)*(r^2+t^2) ≤ sq c d !₂[r,t,0] := by
  obtain ⟨n,f,u⟩ := pythag h
  have a := f vertical
  have b := f !₂[r,t,0]
  rw [←real_inner_self_eq_norm_sq] at a b
  rw [Shadow9.dot n n] at u
  rw [Shadow9.dot n vertical,Shadow9.dot vertical vertical] at a
  rw [Shadow9.dot n !₂[r,t,0],Shadow9.dot (!₂[r,t,0] : Space) !₂[r,t,0]] at b
  simp only [vertical] at a ⊢
  norm_num at u a b ⊢
  linarith only [b,congrArg (fun x => x*(r^2+t^2)) u,congrArg (fun x => x*(r^2+t^2)) a,
    sq_nonneg (n 1*r-n 0*t)]

theorem must_tilt {P : Solid} {s : ℝ} {c d : Space} (g : broad P) (w : fits P s c d)
    {a h : ℝ} (x : P 0= !₂[0,0,0]) (y : P 1= !₂[1,0,0]) (z : P 2= !₂[a,h,0]) :
    s^2*(1-sq c d vertical)*min 1 (min (a^2+h^2) ((1-a)^2+h^2)) ≤ 1 := by
  have r : 0≤1-sq c d vertical := by
    obtain ⟨n,f,_⟩ := pythag w.1
    have t := f vertical
    rw [←real_inner_self_eq_norm_sq,Shadow9.dot vertical vertical] at t
    norm_num [vertical] at t ⊢
    linarith only [t,sq_nonneg ⟪n,(!₂[0,0,1]:Space)⟫]
  have e1 : P 0-P 1= !₂[-1,0,0] := by ext i;fin_cases i <;> norm_num [x,y]
  have e2 : P 0-P 2= !₂[-a,-h,0] := by ext i;fin_cases i <;> norm_num [x,z]
  have e3 : P 1-P 2= !₂[1-a,-h,0] := by ext i;fin_cases i <;> norm_num [y,z]
  have p := triple g w 0 1 2
  rw [e1,e2,e3] at p
  rw [mul_assoc]
  rcases p with q|q|q
  · apply le_trans _ q;apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ (compression w.1 _ _)
    apply mul_le_mul_of_nonneg_left _ r
    norm_num
  · apply le_trans _ q;apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ (compression w.1 _ _)
    apply mul_le_mul_of_nonneg_left _ r
    rw [neg_sq,neg_sq];exact le_trans (min_le_right _ _) (min_le_left _ _)
  apply le_trans _ q;apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (compression w.1 _ _)
  apply mul_le_mul_of_nonneg_left _ r
  rw [neg_sq];exact le_trans (min_le_right _ _) (min_le_right _ _)

#print axioms triple
#print axioms must_tilt
end Five.Add18
