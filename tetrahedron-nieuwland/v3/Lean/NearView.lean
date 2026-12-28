import NearLayout
noncomputable section
namespace NearGeom
open Real Tetra
set_option maxHeartbeats 2000000

def sides (e : Edges) : Sides := ⟨e 0 2,e 1 2,e 0 3,e 1 3,e 2 3⟩
theorem bounded {e : Edges} {a : ℝ}
    (eb : ∀ i j, i ≠ j → a^2 ≤ e i j ∧ e i j ≤ 1) : Bounded a (sides e) := by
  have p := eb 0 2 (by decide)
  have q := eb 1 2 (by decide)
  have r := eb 0 3 (by decide)
  have s := eb 1 3 (by decide)
  have t := eb 2 3 (by decide)
  exact ⟨p.1,p.2,q.1,q.2,r.1,r.2,s.1,s.2,t.1,t.2⟩

def rowX (k : ℝ) (x : Layout) : Row := ![-k/2,k/2,x.u,x.r]
def rowY (x : Layout) : Row := ![0,0,x.v,x.v]
def rowZ (x : Layout) : Row := ![0,0,x.o-x.w/2,x.o+x.w/2]

theorem realization {e : Edges} (re : RegularData e) {k : ℝ} (base : e 0 1 = k^2)
    {x : Layout} (h : Eqns k (sides e) x) : View e (rowX k x) (rowY x) (rowZ x) := by
  obtain ⟨p,q,r,s,t⟩ := h
  simp only [sides] at p q r s t
  have forward : ∀ i j : I, i < j →
      (rowX k x i-rowX k x j)^2 + (rowY x i-rowY x j)^2 +
      (rowZ x i-rowZ x j)^2 = e i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ ) hij)
    all_goals
      simp [rowX,rowY,rowZ]
      linarith only [base,p,q,r,s,t]
  intro i j
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact forward i j hlt
  · simp [re.1]
  · rw [re.2 i j,← forward j i hgt]
    ring

theorem turn {e : Edges} {u v w : Row} (h : View e u v w)
    {b c : ℝ} (rot : b^2+c^2=1) :
    View e u (fun i => c*v i-b*w i) (fun i => b*v i+c*w i) := by
  intro i j
  have eq := congrArg (fun z => z*((v i-v j)^2+(w i-w j)^2)) rot
  linarith only [eq,h i j]

theorem tilt_view {e : Edges} {u v w : Row} (h : View e u v w)
    {z R : ℝ} (R0 : 0 < R) (hr : R^2=1+z^2) :
    View e (fun i => (u i+z*w i)/R) v (fun i => (w i-z*u i)/R) := by
  intro i j
  rw [← h i j]
  have eq := congrArg (fun t => t*((u i-u j)^2+(w i-w j)^2)) hr
  field_simp
  linarith only [eq]

structure Host (e : Edges) (a j h : ℝ) (x y z : Row) : Prop where
  view : View e x y z
  x0 : x 0 = -1/2
  x1 : x 1 = 1/2
  x2 : x 2 = j
  y0 : y 0 = 0
  y1 : y 1 = 0
  y2 : y 2 = h
  hh : 0 < h
  hh0 : 3/4-2*(1-a) ≤ h^2
  hh1 : h^2 ≤ 3/4
  hj : |j| ≤ 1-a
  hj' : 2*j = e 0 2 - e 1 2

theorem host {e : Edges} (re : RegularData e) (base : e 0 1 = 1)
    {a : ℝ} (ha : 0.98 ≤ a) (ha' : a ≤ 1) (he : Bounded a (sides e)) :
    ∃ j h : ℝ, ∃ x y z : Row, Host e a j h x y z := by
  obtain ⟨x,eq,_⟩ := layout ha ha' ha' le_rfl he
  have raw := realization re (k:=1) (by simpa using base) eq
  let t := x.o-x.w/2
  let h := √(x.v^2+t^2)
  have hh : h^2=x.v^2+t^2 := Real.sq_sqrt (by positivity)
  have hj : |x.u| ≤ 1-a := by
    rw [abs_le]
    constructor <;> nlinarith only [eq.e2,he.l0,he.m0,he.l1,he.m1,sq_nonneg (1-a)]
  have hlo : 3/4-2*(1-a) ≤ h^2 := by
    have ju : x.u^2 ≤ (1-a)^2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hj
    have hv := eq.e5
    change x.v^2+t^2 = _ at hv
    linarith only [ju,hh,hv,he.l0,he.m0]
  have hhi : h^2 ≤ 3/4 := by
    have hv := eq.e5
    change x.v^2+t^2 = _ at hv
    linarith only [hh,hv,he.l1,he.m1,sq_nonneg x.u]
  have h0 : 0 < h := by
    nlinarith only [hlo,ha,show 0 ≤ h from Real.sqrt_nonneg _]
  have rot : (-t/h)^2 + (x.v/h)^2 = 1 := by field_simp; linarith only [hh]
  refine ⟨x.u,h,_,_,_,turn raw rot,rfl,rfl,rfl,?_,?_,?_,h0,hlo,hhi,hj,?_⟩
  · simp [rowY,rowZ]
  · simp [rowY,rowZ]
  · change x.v/h*x.v - -t/h*t = h
    field_simp
    linarith only [hh]
  · simpa [sides] using eq.e2

theorem host_inside {e : Edges} {a j h X Y : ℝ} {x y z : Row}
    (hh : Host e a j h x y z) (hy : 0 ≤ Y)
    (lo : -2*(X-j*(Y/h))+Y/h ≤ 1) (hi : 2*(X-j*(Y/h))+Y/h ≤ 1) :
    Inside x y X Y := by
  let b := Y/h
  let L := (1-b)/2-(X-j*b)
  let R := (1-b)/2+(X-j*b)
  have hL : 0 ≤ L := by unfold L b; linarith only [hi]
  have hR : 0 ≤ R := by unfold R b; linarith only [lo]
  have hb : 0 ≤ b := div_nonneg hy hh.hh.le
  refine ⟨![L,R,b,0],⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp [hL,hR,hb]
  · simp [Fin.sum_univ_four,L,R]
  · simp [Fin.sum_univ_four,hh.x0,hh.x1,hh.x2,L,R]
    ring
  · simp [Fin.sum_univ_four,hh.y0,hh.y1,hh.y2,b,div_mul_cancel₀ _ hh.hh.ne']
end NearGeom
