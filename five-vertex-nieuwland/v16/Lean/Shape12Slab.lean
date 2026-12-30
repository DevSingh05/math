import Shape12Width
/-! Absolute and relative transverse thickness exclusions. -/
noncomputable section
namespace Five.Shape12
open Tetra Tetra.Expansion FourVertex Real Rod Meter
open Five.Flat (geom)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000

theorem rectangle_fit {X Y Z : Data} (s w k p q : ℝ) (m : Standard X Y Z) (ph : 0 < Y 2)
    (u : p^2+q^2=1) (ps : 0 < s) (sm : s*(w+k) ≤ 1)
    (width : ∀ i j, (p*X i+q*Y i)-(p*X j+q*Y j) ≤ w)
    (slab : ∀ i j, Z i-Z j ≤ k*Y 2) :
    Witness (geom X Y Z) s := by
  obtain ⟨x0,x1,y0,y1,_,_,_,xx,_,_⟩ := m
  obtain ⟨j,_,lj⟩ := Finset.exists_min_image Finset.univ (fun i => p*X i+q*Y i) Finset.univ_nonempty
  obtain ⟨l,_,ll⟩ := Finset.exists_min_image Finset.univ Z Finset.univ_nonempty
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[0,1,0]
  let c : Space := !₂[p,q,0]
  let d : Space := !₂[0,0,1]
  let t : Plane := (X 2*(s*k)-s*(p*X j+q*Y j), -s*Z l)
  refine ⟨a,b,c,d,t,?_,?_,?_⟩
  · simp only [Ortho2,a,b,Five.triple]; norm_num
  · simp only [Ortho2,c,d,Five.triple]; norm_num [←sq,u]
  intro n
  have member (i : Vertex) : (X i,Y i) ∈ panel (geom X Y Z) a b := by
    have e : shot a b (geom X Y Z i) = (X i,Y i) := by norm_num [shot,a,b,geom,Five.triple]
    rw [← e]; exact Five.corner i
  have m0 := member 0
  have m1 := member 1
  rw [x0,y0] at m0
  rw [x1,y1] at m1
  have image : s • shot c d (geom X Y Z n)+t =
      (X 2*(s*k)+s*((p*X n+q*Y n)-(p*X j+q*Y j)),s*(Z n-Z l)) := by
    ext <;> simp [t,shot,c,d,geom,Five.triple] <;> ring
  rw [image]
  apply Radial.rectangle (convex_convexHull ℝ _) _ _ _ m0 m1 (member 2) (xx 2).1 (xx 2).2 ph
  · exact mul_nonneg ps.le (sub_nonneg.mpr (lj n (Finset.mem_univ _)))
  · linarith only [sm,mul_le_mul_of_nonneg_left (width n j) ps.le]
  · exact mul_nonneg ps.le (sub_nonneg.mpr (ll n (Finset.mem_univ _)))
  linarith only [mul_le_mul_of_nonneg_left (slab n l) ps.le]

theorem transverse {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    (full : Full (geom X Y Z)) {k : ℝ} (pk : 0 ≤ k)
    (slab : ∀ i j, Z i-Z j ≤ k*Y 2) :
    1/(min (2*Y 2) 0.9510566+k) ≤ number (hull (geom X Y Z)) := by
  let w := min (2*Y 2) 0.9510566
  have wp : 0 < w+k := add_pos_of_pos_of_nonneg (lt_min (by positivity) (by norm_num)) pk
  apply lower full (one_div_pos.mpr wp)
  have g0 := m
  obtain ⟨x0,x1,y0,y1,_,_,_,_,disk,diam⟩ := m
  rcases le_total (2*Y 2) 0.9510566 with lo|hi
  · apply rectangle_fit _ w k 0 1 g0 ph (by norm_num) (one_div_pos.mpr wp)
      (by exact le_of_eq (one_div_mul_cancel wp.ne')) _ slab
    intro i j
    have t (a) : |Y a| ≤ Y 2 :=
      le_of_sq_le_sq (by rw [sq_abs];linarith only [disk a,sq_nonneg (Z a)]) ph.le
    rw [show w = 2*Y 2 from min_eq_left lo]
    linarith only [abs_le.mp (t i), abs_le.mp (t j)]
  obtain ⟨z,_,g⟩ := narrow X Y x0 x1 y0 y1 (fun i j => by linarith only [diam i j,sq_nonneg (Z i-Z j)])
  apply rectangle_fit _ w k (ax z) (ay z) g0 ph (unit z) (one_div_pos.mpr wp)
    (by exact le_of_eq (one_div_mul_cancel wp.ne')) _ slab
  rw [show w = 0.9510566 from min_eq_right hi]
  exact fun i j => (g i j).le

theorem slab {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    (full : Full (geom X Y Z)) (h : ∀ i j, Z i-Z j ≤ 0.04169*Y 2) :
    1.0073 ≤ number (hull (geom X Y Z)) := by
  apply le_trans _ (transverse m ph full (k:=0.04169) (by norm_num) h)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [min_le_right (2*Y 2) (0.9510566:ℝ)]

theorem thickness {X Y Z : Data} (m : Standard X Y Z) (ph : 0 < Y 2)
    (full : Full (geom X Y Z)) (bad : number (hull (geom X Y Z)) < 1.0073) :
    1/113 < Y 2 ∧ ∃ i, 1/233 ≤ |Z i| := by
  have g := m
  obtain ⟨x0,x1,y0,y1,z0,z1,_,xx,disk,_⟩ := m
  have l : 1/113 < Y 2 := by
    have j := (Geo11.bound X Y Z x0 x1 y0 y1 z0 z1 ph
      (fun i => (xx i).1) (fun i => (xx i).2) disk full).trans_lt bad
    rw [div_lt_iff₀ (by positivity)] at j
    linarith only [j]
  refine ⟨l,?_⟩
  by_contra! small
  have r (i j) : Z i - Z j ≤ 2/233 := by
    linarith only [abs_lt.mp (small i),abs_lt.mp (small j)]
  let k := (2/233)/Y 2
  have e : k*Y 2 = 2/233 := div_mul_cancel₀ _ ph.ne'
  have q := (transverse g ph full (k:=k) (by unfold k;positivity)
    (fun i j => by rw [e];exact r i j)).trans_lt bad
  have pk : 0 < k := by unfold k;positivity
  rw [div_lt_iff₀ (by positivity)] at q
  rcases le_total (Y 2) 0.3 with left|right
  · have d := mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr left)
    have h : 1 < 1.0073*(2*Y 2+k) := by linarith only [q,min_le_left (2*Y 2) (0.9510566:ℝ)]
    linarith only [mul_lt_mul_of_pos_right h ph,e,d,l]
  have h : 1 < 1.0073*(0.9510566+k) := by linarith only [q,min_le_right (2*Y 2) (0.9510566:ℝ)]
  linarith only [mul_lt_mul_of_pos_right h ph,e,right]
#print axioms transverse
#print axioms thickness
end Five.Shape12
