import FrontierAttempt
/-! Exact planar roll elimination. Along a tangent to the circle keep
the current three supporting points until another point ties one of
them. A tie in a constant function is ignored. -/
noncomputable section
namespace Five.Roll11
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000

abbrev Edge := Fin 3
abbrev Fan := Edge → Vertex → ℝ × ℝ
def run (a : ℝ × ℝ) (p q : ℝ) := a.1*p+a.2*q
def charge (A : Fan) (p q : ℝ) (i j k : Vertex) :=
  run (A 0 i) p q + run (A 1 j) p q + run (A 2 k) p q

def budget (A : Fan) (r p q : ℝ) := ∀ i j k, charge A p q i j k ≤ r

def positive (A : Fan) : Prop :=
  ∀ p q : ℝ, p^2+q^2=1 → ∃ i j k, 0 < charge A p q i j k

lemma shift (a : ℝ × ℝ) (p q u v t : ℝ) :
    run a (p+t*u) (q+t*v)=run a p q+t*run a u v := by unfold run;ring
lemma scale (a : ℝ × ℝ) (p q t : ℝ) : run a (t*p) (t*q)=t*run a p q := by unfold run;ring

lemma tangent (A : Fan) (p q : ℝ) (hp : p^2+q^2=1) (i j k : Vertex) :
    ∃ u v : ℝ, u^2+v^2=1 ∧ p*u+q*v=0 ∧ charge A u v i j k ≤ 0 := by
  rcases le_total (charge A (-q) p i j k) 0 with h|h
  · exact ⟨-q,p,by nlinarith only [hp],by ring,h⟩
  refine ⟨q,-p,by nlinarith only [hp],by ring,?_⟩
  unfold charge run at h ⊢
  linarith only [h]

variable {A : Fan} {r p q : ℝ}
theorem event (pos : positive A) (hr : 0 ≤ r)
    (hp : p^2+q^2=1) (ad : budget A r p q) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ budget A r s t ∧
      ∃ e i j, A e i ≠ A e j ∧ run (A e i) s t = run (A e j) s t := by
  classical
  choose m _ best using fun e => Finset.exists_max_image Finset.univ
    (fun i => run (A e i) p q) Finset.univ_nonempty
  obtain ⟨u,v,n,z,f⟩ := tangent A p q hp (m 0) (m 1) (m 2)
  let slope (x : Edge × Vertex) := run (A x.1 x.2) u v - run (A x.1 (m x.1)) u v
  let slack (x : Edge × Vertex) := run (A x.1 (m x.1)) p q - run (A x.1 x.2) p q
  let T := Finset.univ.filter (fun x => 0 < slope x)
  have nonneg (x) : 0 ≤ slack x := sub_nonneg.mpr (best _ _ (Finset.mem_univ _))
  have active : T.Nonempty := by
    by_contra bad
    have low (e i) : run (A e i) u v ≤ run (A e (m e)) u v := by
      by_contra! g
      exact bad ⟨(e,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr g⟩⟩
    obtain ⟨i,j,k,g⟩ := pos u v n
    unfold charge at g f
    linarith only [g,f,low 0 i,low 1 j,low 2 k]
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image T (fun x => slack x/slope x) active
  have sw : 0 < slope w := (Finset.mem_filter.mp hw).2
  let y := slack w/slope w
  have y0 : 0 ≤ y := div_nonneg (nonneg _) sw.le
  have high (e i) : run (A e i) (p+y*u) (q+y*v) ≤ run (A e (m e)) (p+y*u) (q+y*v) := by
    let x : Edge × Vertex := (e,i)
    have g : y*slope x ≤ slack x := by
      rcases le_or_gt (slope x) 0 with l|l
      · exact (mul_nonpos_of_nonneg_of_nonpos y0 l).trans (nonneg _)
      exact (le_div_iff₀ l).mp (hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
    rw [shift,shift]
    dsimp only [x,slope,slack] at g
    linarith only [g]
  have tag : run (A w.1 w.2) (p+y*u) (q+y*v) =
      run (A w.1 (m w.1)) (p+y*u) (q+y*v) := by
    have g : y*slope w = slack w := div_mul_cancel₀ _ sw.ne'
    unfold slope slack at g
    rw [shift,shift]
    linarith only [g]
  have T0 : 1 ≤ Real.sqrt (1+y^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  let d := (Real.sqrt (1+y^2))⁻¹
  have dd : 0 ≤ d ∧ d ≤ 1 := ⟨by unfold d;positivity,inv_le_one_of_one_le₀ T0⟩
  refine ⟨d*(p+y*u),d*(q+y*v),?_,?_,w.1,w.2,m w.1,?_,?_⟩
  · have sum : (p+y*u)^2+(q+y*v)^2=1+y^2 := by
      linear_combination hp + 2*y*z + y^2*n
    rw [mul_pow,mul_pow,←mul_add,sum]
    unfold d
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  · intro i j k
    unfold charge
    rw [scale,scale,scale,←mul_add,←mul_add]
    apply le_trans _ (mul_le_of_le_one_left hr dd.2)
    apply mul_le_mul_of_nonneg_left _ dd.1
    apply le_trans (add_le_add (add_le_add (high 0 i) (high 1 j)) (high 2 k))
    rw [shift,shift,shift]
    have l := ad (m 0) (m 1) (m 2)
    have g := mul_nonpos_of_nonneg_of_nonpos y0 f
    unfold charge at g l
    linarith only [l,g]
  · intro h
    unfold slope at sw
    rw [h,sub_self] at sw
    exact lt_irrefl _ sw
  · rw [scale,scale,tag]
#print axioms event
end Five.Roll11
