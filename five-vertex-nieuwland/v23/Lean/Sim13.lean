import Panel13
/-! Full planar polygon placements for a fixed pair of oriented views. -/
noncomputable section
namespace Five.Panel13
open Tetra Tetra.Expansion FourVertex Five.Open Set Metric Vertex13
open scoped RealInnerProductSpace
set_option maxHeartbeats 4700000
set_option maxRecDepth 25000

def image (P : Solid) (a b : Space) : Panel := fun i => shot a b (P i)
lemma energy (v : Plane) (p : v≠0) : 0 < v.1*v.1+v.2*v.2 := by
  by_contra! k
  exact p (Prod.ext (by change v.1=0;nlinarith only [k,sq_nonneg v.2])
    (by change v.2=0;nlinarith only [k,sq_nonneg v.1]))

lemma wide_of_ball {H : Panel} (m : (interior (convexHull ℝ (range H))).Nonempty) :
    wide H := by
  intro n nz i
  by_contra! k
  let f := n.1 • LinearMap.fst ℝ ℝ ℝ + n.2 • LinearMap.snd ℝ ℝ ℝ
  have constant : convexHull ℝ (range H) ⊆ {v | f v = pay n (H i)} := by
    apply convexHull_min _ (convex_hyperplane f.isLinear _)
    rintro _ ⟨j,rfl⟩
    exact (k j).symm
  obtain ⟨x,hx⟩ := m
  have ct : Continuous (fun t : ℝ => x+t • n) := by fun_prop
  obtain ⟨ε,p,g⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage ct) (0:ℝ)
    (by simpa using hx : (0:ℝ) ∈ (fun t : ℝ => x+t • n) ⁻¹' interior (convexHull ℝ (range H)))
  have sm : ε/2 ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos p)];linarith
  have u : pay n (x+(ε/2) • n) = pay n x :=
    (show f _ = _ from constant (interior_subset (g sm))).trans (constant (interior_subset hx)).symm
  simp only [pay,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at u
  linarith only [u,mul_pos p (energy n nz)]

lemma wide_image {P : Solid} {a b : Space} (full : Meter.Full P) (o : Ortho2 a b) :
    wide (image P a b) := by
  obtain ⟨R,_,e⟩ := Five.frame o
  apply wide_of_ball
  change (interior (panel P a b)).Nonempty
  rw [←Five.plane_hull P R a b e]
  let L := (proj.comp R.toLinearMap)
  have op : IsOpenMap L := by
    apply (LinearMap.toContinuousLinearMap L).isOpenMap
    rintro ⟨x,y⟩
    refine ⟨R.symm !₂[x,y,0],?_⟩
    change proj (R (R.symm _)) = _
    rw [R.apply_symm_apply];rfl
  obtain ⟨p,hp⟩ := full
  exact ⟨_,op.image_interior_subset _ ⟨_,hp,rfl⟩⟩

abbrev Index := Vertex × Vertex × Vertex
def send (z : Vec) (p : Plane) : Plane :=
  (z 0*p.1 + z 1*p.2 + z 2, z 0*p.2 - z 1*p.1 + z 3)
def row (n p : Plane) : Vec :=
  ![n.1*p.1+n.2*p.2,n.1*p.2-n.2*p.1,n.1,n.2]
def matrix (H Q : Panel) (i : Index) := row (normal H i.1 i.2.1) (Q i.2.2)
def budget (H : Panel) (i : Index) := width H (normal H i.1 i.2.1)
def fits (H Q : Panel) (z : Vec) := ∀ i, send z (Q i) ∈ convexHull ℝ (range H)

lemma value (z : Vec) (n p : Plane) : act (row n p) z = pay n (send z p) := by
  change dotProduct (row n p) z = pay n (send z p)
  simp [dotProduct,Fin.sum_univ_four,row,pay,send]
  ring

theorem agrees {H Q : Panel} (h : wide H) (z : Vec) :
    room (act ∘ matrix H Q) (budget H) z ↔ fits H Q z := by
  constructor
  · intro r i
    apply (test_iff h _).mp
    intro j k
    simpa only [matrix,budget,Function.comp_apply,value] using r (j,k,i)
  intro f
  rintro ⟨i,j,k⟩
  simp only [matrix,budget,Function.comp_apply,value]
  exact support (f k) _

lemma detects {H : Panel} (m : wide H) {w : Plane} (ne : w ≠ 0) :
    ∃ i j, 0 < pay (normal H i j) w := by
  obtain ⟨k,h⟩ := hits H w
  have pt : H k ∈ convexHull ℝ (range H) := subset_convexHull ℝ _ (mem_range_self _)
  by_contra! d
  have inside : H k + w ∈ convexHull ℝ (range H) := by
    apply (test_iff m _).mp
    intro i j
    have l := support pt (normal H i j)
    have e := d i j
    simp only [pay,Prod.fst_add,Prod.snd_add] at e l ⊢
    linarith only [l,e]
  have t := support inside w
  rw [h] at t
  simp only [pay,Prod.fst_add,Prod.snd_add] at t
  linarith only [t,energy w ne]

lemma free {Q : Panel} (w : wide Q) (z : Vec) (ne : z ≠ 0) :
    ∃ k, send z (Q k) ≠ 0 := by
  by_contra! m
  have base (i) := congrArg Prod.fst (m i)
  simp only [send,Prod.fst_zero] at base
  have d : ((z 0,z 1):Plane)=0 := by
    by_contra k
    obtain ⟨j,u⟩ := w _ k 0
    apply u
    simp only [pay]
    linarith only [base 0,base j]
  have p : z 0 = 0 := congrArg Prod.fst d
  have q : z 1 = 0 := congrArg Prod.snd d
  have l := m 0
  simp [send,p,q] at l
  apply ne
  funext i;fin_cases i <;> simp [p,q,l.1,l.2]

lemma bounded_system {H Q : Panel} (m : wide H) (w : wide Q) :
    bounded (act ∘ matrix H Q) := by
  intro z ne
  obtain ⟨k,a⟩ := free w z ne
  obtain ⟨i,j,t⟩ := detects m a
  exact ⟨(i,j,k),by simpa only [matrix,Function.comp_apply,value]⟩

abbrev Ticket := Vertex13.D → Index
def valid (H Q : Panel) (j : Ticket) := accept (matrix H Q) (budget H) j
def answer (H Q : Panel) (j : Ticket) := solve (matrix H Q) (budget H) j

theorem maximum {H Q : Panel} (m : wide H) (w : wide Q) :
    ∃ j, valid H Q j ∧ ∀ z, fits H Q z → sqr z ≤ sqr (answer H Q j) := by
  let zero : Vec := ![0,0,(H 0).1,(H 0).2]
  have one : fits H Q zero := by
    intro i
    simpa [zero,send] using (show H 0 ∈ convexHull ℝ (range H) from
      subset_convexHull ℝ _ (mem_range_self _))
  obtain ⟨j,h,d⟩ := max_exists _ _ (bounded_system m w) ((agrees m _).mpr one)
  exact ⟨j,h,fun z f => d z ((agrees m _).mpr f)⟩

#print axioms maximum
#print axioms wide_image
end Five.Panel13
