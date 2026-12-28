import Thin
import NearGeom
import Affine
noncomputable section
namespace Tetra
open Real
set_option maxHeartbeats 2500000

def Band (e : Edges) (a : ℝ) : Prop :=
  ∀ i j, i ≠ j → a^2 ≤ e i j ∧ e i j ≤ 1

theorem Band.perm {e : Edges} {a : ℝ} (h : Band e a) (σ : Equiv.Perm I) :
    Band (ordered e σ) a :=
  fun _ _ hij => h _ _ (σ.injective.ne hij)

theorem shortBase (e : Edges) (t : ℝ) (h : ∃ i j, i ≠ j ∧ e i j = t) :
    ∃ σ : Equiv.Perm I, let f := ordered e σ
    f 0 1 = t ∧ f 0 3 - f 1 3 ≤ f 0 2 - f 1 2 := by
  obtain ⟨i,j,ne,p⟩ := h
  obtain ⟨σ,u,v⟩ := edge_first ne
  have h0 : ordered e σ 0 1 = t := by simp [ordered,u,v,p]
  let f := ordered e σ
  rcases le_total (f 0 3 - f 1 3) (f 0 2 - f 1 2) with h|h
  · exact ⟨σ,h0,h⟩
  · exact ⟨(Equiv.swap 2 3).trans σ,h0,h⟩

theorem reach_near (e : Edges) (rd : RegularData e) (a : ℝ) (ha : 98/100 ≤ a)
    (u : a ≤ 1) (ab : e 0 1 = 1) (eb : Band e a)
    (exist : ∃ i j, i ≠ j ∧ e i j = a^2) :
    ∃ s, goal + (1-a)/3700 ≤ s ∧ Fits e s := by
  obtain ⟨σ,base,skew⟩ := shortBase e _ exist
  let f := ordered e σ
  let m := f 0 2 - f 1 2 + (f 0 3 - f 1 3)
  obtain ⟨τ,hτ,aligned⟩ : ∃ τ : Equiv.Perm I, ordered e τ 0 1 = 1 ∧
      0 ≤ (ordered e τ 0 2 - ordered e τ 1 2)*m := by
    rcases le_total 0 ((e 0 2-e 1 2)*m) with p|p
    · exact ⟨Equiv.refl _,ab,p⟩
    · exact ⟨Equiv.swap 0 1,(rd.2 1 0).trans ab,
        show 0 ≤ (e 1 2-e 0 2)*m by linarith⟩
  obtain ⟨s,x,y,z,b,c,d,t,g,h,memb⟩ :=
    near_fit _ _ (data_order rd τ) (data_order rd σ) a ha u hτ base
      (eb.perm τ) (eb.perm σ) skew aligned
  exact ⟨s,t,reorder_two g h memb⟩

theorem reach_thin (e : Edges) (good : Good e) (ab : e 0 1 = 1)
    (large : ∀ i j, e i j ≤ 1) (low : Thin e) : Fits e (1015/1000) := by
  rcases le_total (ht e 3) (ht e 2) with h|h
  · obtain ⟨_,realized,_⟩ := id good
    exact oriented_thin good.data ab (possible realized) large (low 2 (.inl rfl)) h
  · let σ : Equiv.Perm I := Equiv.swap 2 3
    obtain ⟨_,realized,_⟩ := good.perm σ
    exact reorder (σ := σ) (oriented_thin (good.perm σ).data ab (possible realized)
      (fun _ _ => large _ _) (low 3 (.inr rfl)) h)

theorem strict_gap (a : ℝ) (p : 0 ≤ a) : goal + (1-a)/3700 < √(103/100) := by
  have l : 1.014888 < √(103/100) := by
    nlinarith [Real.sqrt_nonneg (103/100), Real.sq_sqrt (show (0:ℝ) ≤ 103/100 by norm_num)]
  unfold goal
  linarith [Passage.comparison.1]

theorem normalized_sides (e : Edges) (rd : RegularData e) (a : ℝ)
    (band : Band e a) (i j : I) : 0 ≤ e i j ∧ e i j ≤ 1 := by
  by_cases eq : i = j
  · subst j; rw [rd.1]; norm_num
  · exact ⟨(sq_nonneg a).trans (band _ _ eq).1,(band _ _ eq).2⟩

theorem shifted_min {e : Edges} (t : ℝ) (σ : Equiv.Perm I)
    (low : ∃ i j, i ≠ j ∧ e i j = t) :
    ∃ i j, i ≠ j ∧ ordered e σ i j = t := by
  obtain ⟨i,j,h,g⟩ := low
  exact ⟨σ.symm i,σ.symm j,σ.symm.injective.ne h, by simp [ordered,g]⟩

theorem expanded_or_thin (e : Edges) (good : Good e) (ab : e 0 1 = 1)
    (large : ∀ i j, e i j ≤ 1) (m : Thin e ∨ Impossible e ∨ Expands e (103/100)) :
    ∃ s, √(103/100) ≤ s ∧ Fits e s := by
  obtain ⟨P,realized,indep⟩ := id good
  rcases m with low|bad|ok
  · exact ⟨_,Passage.thin_margin.le,reach_thin e good ab large low⟩
  · exact (possible realized bad).elim
  · exact affine_fit realized indep ok

def eucl (P : I → Space) : Edges := fun i j => dist (P i) (P j)^2

theorem rescale {e : Edges} {s d : ℝ} (h : Fits e s) :
    Fits (fun i j => d^2*e i j) s := by
  obtain ⟨x,y,z,u,v,w,g,r,k⟩ := h
  refine ⟨fun i => d*x i,fun i => d*y i,fun i => d*z i,fun i => d*u i,
    fun i => d*v i,fun i => d*w i,?_,?_,?_⟩
  · intro i j
    dsimp only
    rw [← g i j]; ring
  · intro i j
    dsimp only
    rw [← r i j]; ring
  · intro i
    obtain ⟨p,t,l,m⟩ := k i
    refine ⟨p,t,?_,?_⟩
    · simp_rw [mul_left_comm (p _) d, ← Finset.mul_sum,l]
      ring
    · simp_rw [mul_left_comm (p _) d, ← Finset.mul_sum,m]
      ring

theorem norm_good {P : I → Space} (ind : AffineIndependent ℝ P) (d : ℝ) (p : 0 < d) :
    Good (fun i j => (dist (P i) (P j)/d)^2) := by
  let u : ℝˣ := Units.mk0 d⁻¹ (by positivity)
  refine ⟨u • P,?_,ind.smul ℝ⟩
  intro i j
  change dist (d⁻¹ • P i) (d⁻¹ • P j) ^ 2 = _
  dsimp only
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d⁻¹),div_eq_mul_inv, mul_comm]

end Tetra
