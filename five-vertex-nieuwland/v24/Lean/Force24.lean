import Turn24
/-! No restriction b<1 suffices at every prescribed scale in
fixed frames. Four of the moving vertices hit the four corners of
the host. The translated extremes determine the pole masses. -/
noncomputable section
namespace Five.Turn24
open Tetra FourVertex Tetra.Expansion Real Stack23 Triple22 Retain24
set_option maxHeartbeats 4900000
set_option maxRecDepth 30000
variable {s b r l : ℝ} {z : Plane}

def K (s : ℝ) := polygon (1/2) (1/(10*s^2)) (W s) (D s)

lemma limits (p : 1<s) (i : 0≤l) (m : z-l • W s ∈ Segment23.aperture (1/2)
    (1/(10*s^2)) l (D s)) :
    l/5 ≤ z.1 ∧ z.1 ≤ 1-l/5 ∧ -2*l ≤ 5*s*z.2 ∧ 5*s*z.2 ≤ 1+l := by
  obtain ⟨w,u,v,g⟩ := m
  let h := 1/(10*s^2)
  have ps : 0<s := by linarith
  have t : 0<h := by unfold h;positivity
  let X := z-l • W s-w • D s
  have G : 0≤X.2 ∧ 1/2*X.2≤h*X.1 ∧ h*X.1+(1-1/2)*X.2≤h*(1-l) := g
  have e : 0≤X.1 := (mul_nonneg_iff_of_pos_left t).mp (by linarith only [G])
  have f : X.1≤1-l := (mul_le_mul_iff_right₀ t).mp (by linarith only [G])
  have a : 0≤1-l := e.trans f
  have d : 5*s*h ≤ 1 := by unfold h;field_simp;linarith
  have j : 0≤X.2 ∧ 5*s*X.2≤1-l := by
    refine ⟨G.1,?_⟩
    have b0 : X.2≤h*(1-l) := by linarith only [G]
    linarith only [mul_le_mul_of_nonneg_right d a,mul_le_mul_of_nonneg_left b0 ps.le]
  have ex : 10*s*X.1=10*s*z.1-(5*s+3)*l+6*w := by simp [X,W,D];field_simp;ring
  have ey : 5*s*X.2=5*s*z.2+2*l-4*w := by simp [X,W,D];field_simp;ring
  refine ⟨(mul_le_mul_iff_right₀ ps).mp ?_,(mul_le_mul_iff_right₀ ps).mp ?_,?_,?_⟩
  · linarith only [ex,u,v,mul_le_mul_of_nonneg_right p.le i,mul_nonneg ps.le e]
  · linarith only [ex,u,v,mul_le_mul_of_nonneg_right p.le i,mul_le_mul_of_nonneg_left f ps.le]
  · linarith only [ey,u,mul_nonneg ps.le j.1]
  linarith only [ey,v,j.2]

theorem achieve (p : 1<s) : fit (K s) (Y s) s := by
  have ps : 0<s := by linarith
  have v (i : Vertex) : H s i ∈ K s :=
    subset_convexHull ℝ (Set.range (H s)) (Set.mem_range_self i)
  refine ⟨shift s,fun i => ?_⟩
  rw [turned p]
  fin_cases i
  · exact v 3
  · exact v 4
  · apply Five.triangle (convex_convexHull ℝ (Set.range (H s))) _ _ _ (v 0) (v 3) (v 1)
    all_goals norm_num [H,vertices,W,D,area];field_simp;linarith
  · exact v 1
  exact v 0

lemma costs (p : 1<s) (m : band (1/2) (1/(10*s^2)) (W s) (D s) (Y s) r b) :
    r ≤ s ∧ (r=s → 1≤b) := by
  obtain ⟨L,u,v,t,k⟩ := m
  have box (i) : let Z := r • Y s i+t
                 L/5 ≤ Z.1 ∧ Z.1 ≤ 1-L/5 ∧ -2*(L+b) ≤ 5*s*Z.2 ∧ 5*s*Z.2 ≤ 1+(L+b) := by
    obtain ⟨l,h,g,f⟩ := k i
    have e := limits p (u.trans h) f
    split_ands <;> linarith only [h,g,e]
  have x := (box 3).2.1
  have y := (box 4).1
  have a := congrArg Prod.fst (turned p 3)
  have d := congrArg Prod.fst (turned p 4)
  norm_num [H,vertices] at x y a d
  have w : r*((Y s 3).1-(Y s 4).1)≤1-2*L/5 := by linarith only [x,y]
  have e : s*((Y s 3).1-(Y s 4).1)=1 := by linarith only [a,d]
  have ps : 0<s := by linarith
  refine ⟨?_,?_⟩
  · linarith only [congrArg (r*·) e,mul_le_mul_of_nonneg_left w ps.le,mul_nonneg ps.le u]
  intro z
  subst r
  have f := (box 0).2.2.1
  have g := (box 1).2.2.2
  have q := congrArg Prod.snd (turned p 0)
  have j := congrArg Prod.snd (turned p 1)
  norm_num [H,vertices,W,D] at f g q j
  field_simp at q j
  linarith only [e,w,f,g,q,j]

theorem forced (p : 1<s) :
    IsGreatest {r | fit (K s) (Y s) r} s ∧
    IsLeast {b | 0≤b ∧ b≤1 ∧ band (1/2) (1/(10*s^2)) (W s) (D s) (Y s) s b} 1 := by
  have ps : 0<s := by linarith
  have ph : 0<1/(10*s^2) := by positivity
  have m := achieve p
  exact ⟨⟨m,fun _ g => (costs p ((Retain24.full ph).mpr g)).1⟩,
    ⟨zero_le_one,le_rfl,(Retain24.full ph).mpr m⟩,
    fun _ g => (costs p g.2.2).2 rfl⟩

theorem any_scale (p : 1<s) :
    Meter.Full (P s) ∧ Passage5.Extreme (P s) ∧
    Ortho2 A B ∧ Ortho2 (U s) (V s) ∧
    IsGreatest {r | fit (panel (P s) A B) (Y s) r} s ∧
    s ≤ number (hull (P s)) ∧
    ∀ b<1, ¬ band (1/2) (1/(10*s^2)) (W s) (D s) (Y s) s b := by
  have e : panel (P s) A B=K s := by
    simp only [panel,projected];rfl
  have g : fit (panel (P s) A B) (Y s) s := e.symm ▸ achieve p
  obtain ⟨z,h⟩ := g
  rw [e]
  exact ⟨Turn24.full p,extreme p,host,plug p,(forced p).1,
    Five.lower (Turn24.full p) (zero_lt_one.trans p) ⟨A,B,U s,V s,z,host,plug p,h⟩,
    fun _ f u => (not_le_of_gt f) ((costs p u).2 rfl)⟩
#print axioms costs
#print axioms forced
#print axioms any_scale
end Five.Turn24
