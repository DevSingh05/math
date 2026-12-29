import FiniteFive

/-! Keep the existing bounds on the normalized base and pole readings,
but spend their slack on the nine input distances. In particular
1.000113 · 0.00200077 < 0.002001. -/
noncomputable section
namespace Five.RadialBox.Window
open Tetra Real FourVertex Eight LargerMetric Passage5
open Five.Polar (rho tri0 tri1 tri2 fit_tri recover tri_sq)
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def Close (x y : ℝ) : Prop := |x-y| ≤ 0.00200077
def NineBounds (P : Solid) (t : ℝ) : Prop :=
  Close (dist (P 1) (P 0)^2) 18 ∧ Close (dist (P 2) (P 0)^2) 18 ∧
  Close (dist (P 2) (P 1)^2) 18 ∧
  (∀ i : Fin 3, Close (dist (P 3) (P i.castSucc.castSucc)^2) (6+3*t^2)) ∧
  (∀ i : Fin 3, Close (dist (P 4) (P i.castSucc.castSucc)^2) (6+3*t^2))

private theorem control {a b z : ℝ} (k : rho a b ≤ 1)
    (x : |18*(1+rho a b-3*b)-18*z| ≤ z*0.00200077)
    (y : |18*(1+rho a b+3*(a+b))-18*z| ≤ z*0.00200077)
    (w : |18*(1+rho a b-3*a)-18*z| ≤ z*0.00200077) :
    Base a b z := by
  rw [abs_le] at x y w
  have h : z ≤ 3 := by linarith
  have ha : |a| ≤ 0.00015 := by rw [abs_le];constructor <;> linarith
  have hb : |b| ≤ 0.00015 := by rw [abs_le];constructor <;> linarith
  have g := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have f := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have nn : 0 ≤ rho a b := by unfold rho;linarith only [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  have sm : rho a b ≤ 0.00000021 := by unfold rho;linarith only [g,f,sq_nonneg (a-b)]
  have zl : z ≤ 1.001 := by linarith only [sm,x,y,w]
  have u : |a| ≤ 0.0000495 := by rw [abs_le];constructor <;> linarith only [zl,x,y,w]
  have v : |b| ≤ 0.0000495 := by rw [abs_le];constructor <;> linarith only [zl,x,y,w]
  refine ⟨u,v,?_,?_,nn,?_⟩
  · rw [abs_le]; constructor <;> linarith only [zl,x,y,w]
  · rw [abs_le]; constructor <;> linarith only [nn,sm,zl,x,y,w]
  · unfold rho
    linarith only [sq_le_sq.mpr (u.trans (le_abs_self _)),sq_le_sq.mpr (v.trans (le_abs_self _)),
      sq_nonneg (a-b)]

private theorem nine_start {P : Solid} {t : ℝ} (ne : NineBounds P t)
    {a b r : ℝ} (f : Motion) (k : rho a b ≤ 1)
    (e0 : f (r • P 0) = tri0 a b) (e1 : f (r • P 1) = tri1 a b)
    (e2 : f (r • P 2) = tri2 a b) : Base a b (r^2) := by
  obtain ⟨x,y,w,_⟩ := ne
  obtain ⟨q0,q1,q2⟩ := tri_sq a b
  rw [←e1,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q0
  rw [←e2,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q1
  rw [←e2,←e1,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q2
  have aux {s : ℝ} (h : Close s 18) : |r^2*s-18*r^2| ≤ r^2*0.00200077 := by
    rw [mul_comm 18,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  apply control k
  · rw [←q0]; exact aux x
  · rw [←q1]; exact aux y
  · rw [←q2]; exact aux w

theorem dichotomy {P : Solid} {t : ℝ} (ht : 1.58 < t) (hu : t^2 ≤ 2.5) (n : NineBounds P t) :
    1.0073 < number (hull P) ∨ ∃ (X : Coord) (r : ℝ) (f : Motion), 0 < r ∧ ‖X‖ ≤ 0.0006 ∧
      Set.range (shape t X) = Set.range (fun i => f (r • P i)) := by
  have h10 : P 1 ≠ P 0 := by
    intro h
    have b := n.1
    norm_num [h,Close] at b
  obtain ⟨a,b,r,f,p,k,e0,e1,e2⟩ := fit_tri P h10
  have base := nine_start n f k e0 e1 e2
  let W := fun i => f (r • P i)
  have polar (i : Vertex)
      (h : ∀ j : Fin 3, Close (dist (P i) (P j.castSucc.castSucc)^2) (6+3*t^2)) :
      Readings (W i) a b (r^2) t := by
    have edge (j : Fin 3) :
        |dist (W i) (W j.castSucc.castSucc)^2 - (r^2)*(6+3*t^2)| ≤ 0.002001 := by
      unfold W
      rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs,←mul_sub,
          abs_mul,abs_of_nonneg (sq_nonneg r)]
      have h' : |dist (P i) (P j.castSucc.castSucc)^2-(6+3*t^2)| ≤ 0.00200077 := h j
      exact (mul_le_mul_of_nonneg_left h' (sq_nonneg r)).trans
        (by linarith only [abs_le.mp base.zs])
    intro l
    unfold error
    have w : face a b l = W l.castSucc.castSucc := by
      fin_cases l
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
    rw [w]
    exact edge l
  obtain ⟨_,_,_,p₃,p₄⟩ := n
  have h₃ := polar 3 p₃
  have h₄ := polar 4 p₄
  have same (c : ℝ) (hc : 1.58 < |c|) (g : |axis (W 3)-c| ≤ 0.0004)
      (l : |axis (W 4)-c| ≤ 0.0004) : 1.0073 < number (hull P) := by
    have y := same_side hc base h₃ h₄ g l
    have j : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · rfl
      · rfl
    rw [←j,show W=(fun i => f (r • P i)) from rfl,Move.rebase _ p.ne' P] at y
    exact y
  have e : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · rfl
    · rfl
  rcases h₃.align base ht hu with q|q <;> rcases h₄.align base ht hu with y|y
  · exact Or.inl (same (-t) (by rw [abs_neg];exact ht.trans_le (le_abs_self _)) q y)
  · right; refine ⟨_,r,f,p,coordinates_bound base h₃ h₄ ht q y,?_⟩
    rw [recover,←e]
  · right; refine ⟨_,r,f,p,coordinates_bound base h₄ h₃ ht y q,?_⟩
    rw [recover]
    change _ = Set.range W
    conv_rhs => rw [e]
    ext z
    simp only [Set.mem_range,Fin.exists_fin_succ]
    norm_num
    tauto
  · exact Or.inl (same t (ht.trans_le (le_abs_self _)) q y)
theorem distance (P : Solid) (h : NineBounds P theta) :
    Origin.scale ≤ number (hull P) ∧
    (¬ SameShape P → Origin.scale < number (hull P)) := by
  obtain ⟨ta,tb⟩ := Origin.verified.height
  have l : 1.58 < theta := by linarith
  have u : theta^2 ≤ 2.5 := by nlinarith
  rcases dichotomy l u h with b|⟨X,r,f,p,k,e⟩
  · have z : Origin.scale < number (hull P) := by linarith only [b,Origin.scale_interval.2]
    exact ⟨z.le,fun _ => z⟩
  have eq : number (hull (shape theta X)) = number (hull P) := by
    rw [hull,e];exact Move.rebase f p.ne' P
  rw [←eq]
  refine ⟨le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by norm_num))) (expanded_gain X k),?_⟩
  intro ne
  apply expanded_strict X _ k
  rintro rfl
  exact ne ⟨r,f,p,e⟩

theorem rigidity (P : Solid) (h : NineBounds P theta)
    (e : number (hull P) ≤ Origin.scale) :
    SameShape P ∧ number (hull P) = Origin.scale := by
  obtain ⟨k,g⟩ := distance P h
  exact ⟨by by_contra v;exact not_lt_of_ge e (g v),le_antisymm e k⟩


#print axioms distance
#print axioms rigidity
end Five.RadialBox.Window
