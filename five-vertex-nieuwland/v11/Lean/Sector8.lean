import EndView
import ZoneFrame

/-! Continuous pruning by transverse widths. The horizontal coordinates
of the two extra points never enter the end-on projection. -/
noncomputable section
namespace Five.Sector8
open Tetra FourVertex Meter Cells EndView Real
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {x : Cells.E} {s p q D F : ℝ}

/-- A two-width bound on the three separate supporting lines. -/
theorem widths {X Y : Val} {a h : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 1) (ph : 0 ≤ h)
    (ps : 0 ≤ s) (u : ∀ i j, X i - X j ≤ D) (v : ∀ i j, Y i - Y j ≤ F)
    (room : s * (h*D + F) ≤ h) : clears a h s X Y := by
  intro i j k
  apply le_trans _ room
  apply mul_le_mul_of_nonneg_left _ ps
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left (u j i) ph,
    mul_le_mul_of_nonneg_left (v i k) a₀, mul_le_mul_of_nonneg_left (v j k) (sub_nonneg.mpr a₁)]

theorem transverse (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (ph : 0 < x 1)
    (ps : 0 ≤ s) (u : ∀ i j, ix x 1 i - ix x 1 j ≤ D)
    (v : ∀ i j, ix x 2 i - ix x 2 j ≤ F)
    (room : s * (x 1 * D + F) ≤ x 1) : Witness (geom x) s := by
  apply fit (p:=1) (q:=0) (e:=1) (by norm_num) (by norm_num) ph
  simpa [clears,fee,turnX,turnY] using widths a.1 a.2 ph.le ps u v room

def rangeY (x : Cells.E) : ℝ := max (x 1) (max (x 3) (x 6)) - min 0 (min (x 3) (x 6))
def rangeZ (x : Cells.E) : ℝ := max 0 (max (x 4) (x 7)) - min 0 (min (x 4) (x 7))

theorem range_fit (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (ph : 0 < x 1)
    (ps : 0 ≤ s) (room : s * (x 1 * rangeY x + rangeZ x) ≤ x 1) :
    Witness (geom x) s := by
  have y (i : Vertex) :
      min 0 (min (x 3) (x 6)) ≤ ix x 1 i ∧ ix x 1 i ≤ max (x 1) (max (x 3) (x 6)) := by
    fin_cases i <;> simp [ix,data,min_le_iff,le_max_iff,ph.le]
  have z (i : Vertex) :
      min 0 (min (x 4) (x 7)) ≤ ix x 2 i ∧ ix x 2 i ≤ max 0 (max (x 4) (x 7)) := by
    fin_cases i <;> simp [ix,data,min_le_iff,le_max_iff]
  exact transverse a ph ps (fun i j => sub_le_sub (y i).2 (y j).1)
    (fun i j => sub_le_sub (z i).2 (z j).1) room

/-- Every point of the slab is covered at 20/19, including the endpoints.
No restrictions are imposed on x 2 or x 5. -/
theorem slab (full : Full (geom x)) (a : 0 ≤ x 0 ∧ x 0 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.8)
    (y : 0 ≤ x 3 ∧ x 3 ≤ 0.55) (z : |x 4| ≤ 0.06)
    (u : 0 ≤ x 6 ∧ x 6 ≤ 0.55) (v : |x 7| ≤ 0.06) :
    20/19 ≤ number (hull (geom x)) := by
  have ph : 0 < x 1 := by linarith only [h.1]
  apply Five.lower full (by norm_num)
  apply range_fit a ph (by norm_num)
  have f : rangeZ x ≤ 0.12 := by
    unfold rangeZ
    have hi : max 0 (max (x 4) (x 7)) ≤ 0.06 :=
      max_le (by norm_num) (max_le (abs_le.mp z).2 (abs_le.mp v).2)
    have lo : -0.06 ≤ min 0 (min (x 4) (x 7)) :=
      le_min (by norm_num) (le_min (abs_le.mp z).1 (abs_le.mp v).1)
    linarith only [hi,lo]
  have d : rangeY x ≤ max (x 1) 0.55 := by
    unfold rangeY
    rw [min_eq_left (le_min y.1 u.1),sub_zero]
    exact max_le_max le_rfl (max_le y.2 u.2)
  rcases le_total (x 1) 0.55 with l|l
  · rw [max_eq_right l] at d
    linarith only [h.1,f,mul_le_mul_of_nonneg_left d ph.le]
  · rw [max_eq_left l] at d
    have r := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.2)
    linarith only [h.2,r,f,mul_le_mul_of_nonneg_left d ph.le]

theorem slab_strict (full : Full (geom x)) (a : 0 ≤ x 0 ∧ x 0 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.8)
    (y : 0 ≤ x 3 ∧ x 3 ≤ 0.55) (z : |x 4| ≤ 0.06)
    (u : 0 ≤ x 6 ∧ x 6 ≤ 0.55) (v : |x 7| ≤ 0.06) :
    Origin.scale < number (hull (geom x)) :=
  lt_of_lt_of_le (by linarith only [Passage5.endpoints.2]) (slab full a h y z u v)

/-- Any unresolved point must pass the following test for every direction
in the transverse plane. This includes horizontal and vertical extrema
realized by different vertices. -/
theorem required (full : Full (geom x)) (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (ph : 0 < x 1)
    (low : number (hull (geom x)) ≤ Origin.scale)
    (unit : p^2 + q^2 = 1)
    (u : ∀ i j, turnX x p q i - turnX x p q j ≤ D)
    (v : ∀ i j, turnY x p q 1 i - turnY x p q 1 j ≤ F) :
    0.99282798 * x 1 < x 1 * D + F := by
  by_contra! bad
  have wt : Witness (geom x) 1.007223825343 := by
    apply fit unit (e:=1) (by norm_num) ph
    apply widths a.1 a.2 ph.le (by norm_num) u v
    linarith only [bad,ph]
  linarith only [low,Passage5.endpoints.2,Five.lower full (by norm_num) wt]

private lemma height (z : Zone.Reduced x) : 0 < x 1 := by
  linarith only [z.2.2.1.1]

private lemma apex (z : Zone.Reduced x) : 0 ≤ x 0 ∧ x 0 ≤ 1 :=
  ⟨z.2.1.1,by linarith only [z.2.1.2]⟩

private lemma disk (z : Zone.Reduced x) (i : Vertex) :
    ix x 1 i ^ 2 + ix x 2 i ^ 2 ≤ x 1 ^ 2 := by
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := z
  fin_cases i
  · change (0:ℝ)^2 + 0^2 ≤ _
    simpa using sq_nonneg (x 1)
  · change (0:ℝ)^2 + 0^2 ≤ _
    simpa using sq_nonneg (x 1)
  · change (x 1)^2 + 0^2 ≤ _
    simp
  · exact u
  · exact v

private lemma proj_bound {a b h : ℝ} (unit : p^2+q^2=1)
    (uv : a^2+b^2 ≤ h^2) (ph : 0 ≤ h) : |p*a+q*b| ≤ h := by
  apply le_of_sq_le_sq _ ph
  rw [sq_abs]
  linarith only [uv,congrArg (fun t => t*(a^2+b^2)) unit,sq_nonneg (p*b-q*a)]

/-- In a normalized candidate every transverse width exceeds this
height-dependent lower bound. -/
theorem necessary_width (z : Zone.Reduced x) (low : number (hull (geom x)) ≤ Origin.scale)
    (unit : p^2+q^2=1)
    (v : ∀ i j, turnY x p q 1 i - turnY x p q 1 j ≤ F) :
    (0.99282798 - 2*x 1)*x 1 < F := by
  have h := height z
  have d (i : Vertex) : |turnX x p q i| ≤ x 1 := proj_bound unit (disk z i) h.le
  have u (i j : Vertex) : turnX x p q i - turnX x p q j ≤ 2*x 1 := by
    linarith only [(abs_le.mp (d i)).2,(abs_le.mp (d j)).1]
  linarith only [required (Box7.genuine z.1) (apex z) h low unit u v]

/-- This one-sided lower bound is twice as strong as the symmetric
thickness bound when the last two heights have the same sign. -/
theorem necessary_z (z : Zone.Reduced x) (low : number (hull (geom x)) ≤ Origin.scale) :
    (0.99282798 - 2*x 1)*x 1 < x 4 - min 0 (x 7) := by
  apply necessary_width z low (p:=1) (q:=0) (by norm_num)
  obtain ⟨_,_,_,_,_,w,s,_⟩ := z
  have u : 0 ≤ x 4 := by linarith only [w]
  have bound (i : Vertex) : min 0 (x 7) ≤ ix x 2 i ∧ ix x 2 i ≤ x 4 := by
    fin_cases i
    · exact ⟨min_le_left _ _,u⟩
    · exact ⟨min_le_left _ _,u⟩
    · exact ⟨min_le_left _ _,u⟩
    · exact ⟨(min_le_left _ _).trans u,le_rfl⟩
    · exact ⟨min_le_right _ _,(abs_le.mp s).2⟩
  intro i j
  simpa [turnY] using sub_le_sub (bound i).2 (bound j).1

/- In the transverse disk, compress the triangle with vertices
(0,0), (h,0), (a,b) into a strip of width (√3/2)h. If its usual
height exceeds the bound, a sixty-degree turn suffices. -/
private lemma narrow {a b h d : ℝ} (ph : 0 < h) (pd : 0 < d) (e : d^2 = 3/4)
    (r : a^2+b^2 ≤ h^2) :
    ∃ p q : ℝ, p^2+q^2=1 ∧ 0 ≤ q ∧ q ≤ d ∧ -(d*h) ≤ p*b-q*a ∧ p*b-q*a ≤ 0 := by
  rcases le_total |b| (d*h) with tiny|tall
  · rcases le_total b 0 with hb|hb
    · exact ⟨1,0,by norm_num,le_rfl,pd.le,by linarith only [(abs_le.mp tiny).1],
        by linarith only [hb]⟩
    · exact ⟨-1,0,by norm_num,le_rfl,pd.le,by linarith only [(abs_le.mp tiny).2],
        by linarith only [hb]⟩
  have z : |b| ≤ h := by
    apply le_of_sq_le_sq _ ph.le
    rw [sq_abs]; linarith only [r,sq_nonneg a]
  have zv : (d*h)^2 ≤ b^2 := by
    rw [←sq_abs b]
    exact pow_le_pow_left₀ (mul_pos pd ph).le tall 2
  have he : d^2*h^2=3/4*h^2 := by rw [e]
  have ar : d^2*(a^2+b^2) ≤ d^2*h^2 := mul_le_mul_of_nonneg_left r (sq_nonneg d)
  have eb : d^2*b^2=3/4*b^2 := by rw [e]
  have lo : -(d*a) ≤ |b|/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_abs]
    linarith only [ar,eb,zv]
  have hi : d*a ≤ d*h-|b|/2 := by
    have dh : 1/2 ≤ d := by nlinarith only [e,pd]
    apply le_of_sq_le_sq _ (by linarith only [z,mul_le_mul_of_nonneg_right dh ph.le])
    rw [sub_sq,div_pow,sq_abs]
    have g := mul_le_mul_of_nonneg_right tall (abs_nonneg b)
    rw [←sq,sq_abs] at g
    linarith only [ar,eb,g]
  rcases le_total b 0 with u|u
  · rw [abs_of_nonpos u] at lo hi
    exact ⟨1/2,d,by linarith only [e],pd.le,le_rfl,by linarith only [hi],by linarith only [lo]⟩
  · rw [abs_of_nonneg u] at lo hi
    exact ⟨-1/2,d,by linarith only [e],pd.le,le_rfl,by linarith only [hi],by linarith only [lo]⟩

private lemma one_radius (z : Zone.Reduced x) (low : number (hull (geom x)) ≤ Origin.scale)
    (i j : Vertex) (pair : (3=i ∨ 3=j) ∧ (4=i ∨ 4=j)) :
    (0.12680257 - 2*x 1)*x 1 < √(ix x 1 i ^ 2 + ix x 2 i ^ 2) := by
  let d := √(3/4:ℝ)
  have pd : 0 < d := by unfold d; positivity
  have ed : d^2 = 3/4 := Real.sq_sqrt (by norm_num)
  have ph := height z
  obtain ⟨p,q,e,q0,q1,l,u⟩ := narrow ph pd ed (disk z j)
  let r := √(ix x 1 i ^ 2 + ix x 2 i ^ 2)
  let f := turnY x p q 1
  have pr : 0 ≤ r := Real.sqrt_nonneg _
  have g : |f i| ≤ r := by
    have b : ix x 2 i ^ 2 + ix x 1 i ^ 2 ≤ r^2 := by
      unfold r
      rw [Real.sq_sqrt (by positivity),add_comm]
    simpa [f,turnY,sub_eq_add_neg] using
      (proj_bound (p:=p) (q:=-q) (by rw [neg_sq]; exact e) b pr)
  have other (k : Vertex) (ne : k ≠ i) : -(d*x 1) ≤ f k ∧ f k ≤ 0 := by
    have tail (eq : k=j) : -(d*x 1) ≤ f k ∧ f k ≤ 0 := by
      rw [eq]; simpa [f,turnY] using And.intro l u
    have dp := mul_pos pd ph
    fin_cases k
    · norm_num [f,turnY,ix,data];exact dp.le
    · norm_num [f,turnY,ix,data];exact dp.le
    · norm_num [f,turnY,ix,data]
      exact ⟨mul_le_mul_of_nonneg_right q1 ph.le,mul_nonneg q0 ph.le⟩
    · exact tail (pair.1.resolve_left ne)
    · exact tail (pair.2.resolve_left ne)
  have bound (k t : Vertex) : f k - f t ≤ d*x 1 + r := by
    have dp := mul_pos pd ph
    by_cases h : k=i
    · subst k
      by_cases h : t=i
      · rw [h];linarith only [dp,pr]
      · linarith only [(abs_le.mp g).2,(other t h).1]
    · by_cases e' : t=i
      · rw [e'];linarith only [dp,(abs_le.mp g).1,(other k h).2]
      · linarith only [(other k h).2,(other t e').1,pr]
  have db : d ≤ 0.86602541 := by nlinarith only [ed]
  linarith only [necessary_width z low e bound,mul_le_mul_of_nonneg_right db ph.le]

/-- In a thin normalized counterexample, neither of the two remaining
vertices may lie close to the diameter line. -/
theorem necessary_radii (z : Zone.Reduced x) (low : number (hull (geom x)) ≤ Origin.scale) :
    (0.12680257 - 2*x 1)*x 1 < √(x 3^2+x 4^2) ∧
    (0.12680257 - 2*x 1)*x 1 < √(x 6^2+x 7^2) :=
  ⟨one_radius z low 3 4 (by decide),one_radius z low 4 3 (by decide)⟩

#print axioms necessary_radii
#print axioms necessary_z
#print axioms slab_strict
#print axioms required
end Five.Sector8
