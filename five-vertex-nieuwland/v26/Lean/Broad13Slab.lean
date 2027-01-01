import Broad13Frame

/-! The same diameter triangle receives the plug when its short side is
aligned with any slab direction. The orthogonal row is chosen afterwards. -/
noncomputable section
namespace Five.Broad13
open Tetra FourVertex Tetra.Expansion Real Rod Meter
open Five.Flat (geom)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000

theorem rectangle {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    {c d : Space} {s w k : ℝ} (u : Ortho2 c d) (ps : 0 < s) (sm : s*(w+k) ≤ 1)
    (width : spread (geom X Y Z) c w) (slab : spread (geom X Y Z) d (k*Y 2)) :
    Witness (geom X Y Z) s := by
  obtain ⟨x0,x1,y0,y1,_,_,_,xx,_,_⟩ := m
  let P := geom X Y Z
  obtain ⟨j,_,lj⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪c,P i⟫) Finset.univ_nonempty
  obtain ⟨l,_,ll⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪d,P i⟫) Finset.univ_nonempty
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[0,1,0]
  let t : Plane := (X 2*(s*k)-s*⟪c,P j⟫, -s*⟪d,P l⟫)
  refine ⟨a,b,c,d,t,?_,u,?_⟩
  · simp only [Ortho2,a,b,Five.triple]; norm_num
  intro n
  let A := panel P a b
  have member (i : Vertex) : (X i,Y i) ∈ A := by
    have e : shot a b (P i) = (X i,Y i) := by norm_num [shot,a,b,P,geom,Five.triple]
    rw [← e]; exact Five.corner i
  have m0 := member 0
  have m1 := member 1
  rw [x0,y0] at m0
  rw [x1,y1] at m1
  have image : s • shot c d (P n)+t =
      (X 2*(s*k)+s*(⟪c,P n⟫-⟪c,P j⟫),s*(⟪d,P n⟫-⟪d,P l⟫)) := by
    ext <;> simp [t,shot] <;> ring
  change s • shot c d (P n)+t ∈ A
  rw [image]
  apply Radial.rectangle (convex_convexHull ℝ _) _ _ _ m0 m1 (member 2) (xx 2).1 (xx 2).2 ph
  · exact mul_nonneg ps.le (sub_nonneg.mpr (lj n (Finset.mem_univ _)))
  · linarith only [sm,mul_le_mul_of_nonneg_left (width n j) ps.le]
  · exact mul_nonneg ps.le (sub_nonneg.mpr (ll n (Finset.mem_univ _)))
  linarith only [mul_le_mul_of_nonneg_left (slab n l) ps.le]

theorem any_slab {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    (full : Full (geom X Y Z)) {k : ℝ} (pk : 0 ≤ k)
    {n : Space} (sn : ⟪n,n⟫=1) (slab : spread (geom X Y Z) n (k*Y 2)) :
    1/(min (2*Y 2) 0.9510566 + k) ≤ number (hull (geom X Y Z)) := by
  have pos : 0 < min (2*Y 2) 0.9510566+k :=
    add_pos_of_pos_of_nonneg (lt_min (by positivity) (by norm_num)) pk
  obtain ⟨_,h,g⟩ := narrow m ph sn
  exact lower full (one_div_pos.mpr pos) (rectangle m ph h (one_div_pos.mpr pos)
    (one_div_mul_cancel pos.ne').le g slab)

def thick (P : Solid) (w : ℝ) : Prop :=
  ∀ n : Space, ⟪n,n⟫=1 → ∃ i j, w<⟪n,P i⟫-⟪n,P j⟫

theorem forced {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    (full : Full (geom X Y Z)) (low : number (hull (geom X Y Z)) < 1.0073) :
    thick (geom X Y Z) 0.0086 := by
  have h := (Shape12.thickness m ph full low).1
  intro n sn
  by_contra! fail
  let k := 0.0086/Y 2
  have eq : k*Y 2 = 0.0086 := div_mul_cancel₀ _ ph.ne'
  have pk : 0<k := by unfold k;positivity
  have t := (any_slab m ph full pk.le sn (by rw [eq];exact fail)).trans_lt low
  rw [div_lt_iff₀ (by positivity)] at t
  rcases le_total (Y 2) 0.3 with l|r
  · have f := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr l)
    have e : 1 < 1.0073*(2*Y 2+k) := by linarith only [t,min_le_left (2*Y 2) (0.9510566:ℝ)]
    linarith only [mul_lt_mul_of_pos_right e ph,eq,f,h]
  have e : 1 < 1.0073*(0.9510566+k) := by linarith only [t,min_le_right (2*Y 2) (0.9510566:ℝ)]
  linarith only [mul_lt_mul_of_pos_right e ph,eq,r]

#print axioms forced
#print axioms any_slab
end Five.Broad13
