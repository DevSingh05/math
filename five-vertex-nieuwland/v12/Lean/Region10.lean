import Region10Low

/-! Uniform passage for thin trapezoids with independently varying
upper and lower corners. The apex may have any transverse offset
and any positive height. -/
noncomputable section
namespace Five.Strip10
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

theorem plate_result (d : Data) (f : Meter.Full d.P) (m : Plate d ∨ 2.18*d.b ≤ d.H) :
    1.01 ≤ number (hull d.P) ∧ ∀ t, 0 < t → t < 1.01 → passes (hull d.P) t := by
  have g := m.elim d.complete d.away
  exact ⟨lower f (by norm_num [s]) g,Roof.strict_of_witness f (by norm_num [s]) g⟩

def tent (a b c d x y z : ℝ) : Solid :=
  ![!₂[0,a,0],!₂[0,-b,0],!₂[1,c,0],!₂[1,-d,0],!₂[x,y,z]]

lemma vertical (K : Set Space) (cv : Convex ℝ K) {x a b u : ℝ}
    (hi : (!₂[x,a,0] : Space) ∈ K) (lo : (!₂[x,-b,0] : Space) ∈ K)
    (pos : 0 < a+b) (l : -b ≤ u) (h : u ≤ a) : (!₂[x,u,0] : Space) ∈ K := by
  have m := cv hi lo (div_nonneg (by linarith : 0 ≤ u+b) pos.le)
    (div_nonneg (sub_nonneg.mpr h) pos.le) (by field_simp;ring)
  convert m using 1
  ext j;fin_cases j <;> norm_num <;> field_simp <;> ring

theorem dimension {a b c d x y z : ℝ} (p : 0 < a+b) (u : 0 < z) :
    Meter.Full (tent a b c d x y z) := by
  let Q : I → Space := ![!₂[0,a,0],!₂[0,-b,0],!₂[1,c,0],!₂[x,y,z]]
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w s r
    rw [Finset.weightedVSub_eq_linear_combination _ s,Fin.sum_univ_four] at r
    rw [Fin.sum_univ_four] at s
    have a₀ := congrArg (fun v : Space => v 0) r
    have a₁ := congrArg (fun v : Space => v 1) r
    have a₂ := congrArg (fun v : Space => v 2) r
    norm_num [Q] at a₂
    have last := a₂.resolve_right u.ne'
    norm_num [Q,last] at a₀ a₁
    have l : w 0 * (a+b) = 0 := by linear_combination a₁ + b*s - (b+c)*a₀ - b*last
    have h := (mul_eq_zero.mp l).resolve_right p.ne'
    intro i
    fin_cases i <;> simp <;> linarith
  let f : I → Vertex := ![0,1,2,4]
  have row (i) : Q i = tent a b c d x y z (f i) := by fin_cases i <;> rfl
  have sub : Set.range Q ⊆ Set.range (tent a b c d x y z) :=
    Set.range_subset_iff.mpr fun i => ⟨f i,(row i).symm⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ sub))

lemma ground {a b c d w : ℝ} (x y z : ℝ) (pw : 0 < w)
    (pa : 0.92*w ≤ a ∧ a ≤ w) (pb : 0.92*w ≤ b ∧ b ≤ w)
    (pc : 0.92*w ≤ c ∧ c ≤ w) (pd : 0.92*w ≤ d ∧ d ≤ w) :
    ∀ X Y, 0 ≤ X → X ≤ 1 → |Y| ≤ 0.92*w → (!₂[X,Y,0] : Space) ∈ hull (tent a b c d x y z) := by
  let P := tent a b c d x y z
  have mem (i) : P i ∈ hull P := subset_convexHull _ _ (Set.mem_range_self i)
  have cv : Convex ℝ (hull P) := convex_convexHull ℝ _
  have ac : 0 < a+b := by linarith
  have dc : 0 < c+d := by linarith
  intro X Y h k u
  have l : (!₂[0,Y,0] : Space) ∈ hull P :=
    vertical _ cv (mem 0) (mem 1) ac (by linarith [abs_le.mp u]) (by linarith [abs_le.mp u])
  have r : (!₂[1,Y,0] : Space) ∈ hull P :=
    vertical _ cv (mem 2) (mem 3) dc (by linarith [abs_le.mp u]) (by linarith [abs_le.mp u])
  have e := cv l r (sub_nonneg.mpr k) h (by ring)
  convert e using 1
  ext i;fin_cases i <;> norm_num;ring

theorem trapezoid {a b c d w x z : ℝ} (pw : 0 < w) (thin : w ≤ 1/64)
    (pa : 0.92*w ≤ a ∧ a ≤ w) (pb : 0.92*w ≤ b ∧ b ≤ w)
    (pc : 0.92*w ≤ c ∧ c ≤ w) (pd : 0.92*w ≤ d ∧ d ≤ w)
    (hx : 0 ≤ x ∧ x ≤ 1) (y : ℝ) (hz : 0 < z) :
    1.01 ≤ number (hull (tent a b c d x y z)) ∧
      ∀ t, 0 < t → t < 1.01 → passes (hull (tent a b c d x y z)) t := by
  let P := tent a b c d x y z
  have ac : 0 < a+b := by linarith
  have inner := ground x y z pw pa pb pc pd
  have zero : |(0:ℝ)| ≤ 0.92*w := by rw [abs_zero];linarith
  have left : (0:Space) ∈ hull P := by
    have e : (0:Space)=!₂[0,0,0] := by ext i;fin_cases i <;> rfl
    rw [e];exact inner 0 0 le_rfl zero_le_one zero
  let A : Data := ⟨P,w,x,y,z,pw,thin,hx.1,hx.2,hz,rfl,by
    intro i m
    fin_cases i
    all_goals try exact (m rfl).elim
    all_goals norm_num [P,tent,abs_le]; constructor <;> linarith,
    left,inner 1 0 zero_le_one le_rfl zero⟩
  apply plate_result A (dimension ac hz)
  left
  intro U V h k v
  have l := inner U V (by linarith) (by linarith) v
  have e : Ortho2 axis side := by simp only [Ortho2,axis,side,Five.triple];norm_num
  obtain ⟨F,_,q⟩ := frame e
  have g : shot axis side (!₂[U,V,0]:Space)=(U,V) := by norm_num [shot,axis,side,Five.triple]
  rw [←g,←plane_hull _ _ _ _ q,←q]
  exact ⟨_,l,rfl⟩

#print axioms plate_result
#print axioms trapezoid
end Five.Strip10
