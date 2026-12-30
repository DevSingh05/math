import Tri16Slope
/-! For a fixed pair of slopes only the equatorial triangle matters.
The crossing point and the split of the total height may vary freely. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open scoped RealInnerProductSpace
set_option maxRecDepth 36000
set_option maxHeartbeats 5800000
variable {a h x y u p q v r t s : ℝ}

def slopes (x y u p q v r t : ℝ) :=
  p-x = (u+v)*r ∧ q-y = (u+v)*t

lemma pole {a h : ℝ} (g : slopes x y u p q v r t) :
    family a h x y u p q v 4-family a h x y u p q v 3 = (u+v) • dir r t := by
  ext i;fin_cases i <;> simp [family,dir,g.1,g.2,add_comm]

lemma extend_base (m : Cross a h x y u p q v) (g : slopes x y u p q v r t)
    {l z c : ℝ} (bound : ∀ j ∈ base,
      l*⟪U r t,family a h x y u p q v j⟫+z*⟪V r t,family a h x y u p q v j⟫ ≤ c) (i : Vertex) :
    l*⟪U r t,family a h x y u p q v i⟫+z*⟪V r t,family a h x y u p q v i⟫ ≤ c := by
  let b := l • U r t+z • V r t
  have orth : ⟪b,dir r t⟫=0 := by
    simp only [b,inner_add_left,real_inner_smul_left,(perpendicular r t).1,
      (perpendicular r t).2,mul_zero,add_zero]
  have f : ∀ j ∈ base, ⟪b,family a h x y u p q v j⟫ ≤ c := by
    simpa only [b,inner_add_left,real_inner_smul_left] using bound
  simpa only [b,inner_add_left,real_inner_smul_left] using transfer m.meet (pole g) orth f i

theorem align (m : Cross a h x y u p q v) (g : slopes x y u p q v r t) (ps : 0<s)
    (room : feeOK a (W r t) (K t) (B a h r t) s) :
    s ≤ number (hull (family a h x y u p q v)) := by
  let Q := family a h x y u p q v
  let H := panel Q F Oblique14.Y
  have w (i) : (Q i 0,Q i 1) ∈ H := by
    simpa [H,shot,Shadow9.dot,F,Oblique14.Y] using Five.corner (P:=Q) (a:=F) (b:=Oblique14.Y) i
  have w0 : ((0,0):Plane) ∈ H := w 0
  have w1 : ((1,0):Plane) ∈ H := w 1
  have w2 : (a,h) ∈ H := w 2
  obtain ⟨A,i0,i1,i2⟩ := (horizontal m.ph (div_pos (mp t) (dp r t))
    (one_div_pos.mpr (mp t)) ps).mp room
  have cap (i : Vertex) (k : i∈base) : sides a h s ⟪U r t,Q i⟫ ⟪V r t,Q i⟫ A := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · change sides a h s ⟪U r t,(!₂[0,0,0]:Space)⟫ ⟪V r t,(!₂[0,0,0]:Space)⟫ A
      rw [(on_base r t 0 0).1,(on_base r t 0 0).2]
      simpa [B] using i0
    · change sides a h s ⟪U r t,(!₂[1,0,0]:Space)⟫ ⟪V r t,(!₂[1,0,0]:Space)⟫ A
      rw [(on_base r t 1 0).1,(on_base r t 1 0).2]
      simpa [B,W] using i1
    change sides a h s ⟪U r t,(!₂[a,h,0]:Space)⟫ ⟪V r t,(!₂[a,h,0]:Space)⟫ A
    rw [(on_base r t a h).1,(on_base r t a h).2];exact i2
  apply Five.lower (Oblique14.full m.ph m.pu) ps
  refine ⟨F,Oblique14.Y,U r t,V r t,(A,0),by simp only [F,Oblique14.Y,Ortho2,Five.triple];norm_num,camera r t,?_⟩
  intro i
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ w0 w1 w2
  · simpa [area] using m.ph
  · have d := extend_base m g (l:=0) (z:=-s) (c:=0) (by
      intro j k;linarith only [(cap j k).1]) i
    simp [area,shot];linarith only [d]
  · have d := extend_base m g (l:=h*s) (z:=(1-a)*s) (c:=h-h*A) (by
      intro j k;linarith only [(cap j k).2.2]) i
    simp [area,shot];linarith only [d]
  have d := extend_base m g (l:=-h*s) (z:=a*s) (c:=h*A) (by
    intro j k;linarith only [(cap j k).2.1]) i
  simp [area,shot];linarith only [d]
#print axioms align
end Five.Tri16
