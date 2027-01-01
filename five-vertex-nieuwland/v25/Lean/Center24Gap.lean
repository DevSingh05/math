import Center24Triple
/-! Shrink the moving image about its own centroid to create
a margin in every unit direction. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Oblique14 Tetra.Expansion
open Center23 (unit normal gap)
open Panel13 (pay)
set_option maxHeartbeats 5700000
set_option maxRecDepth 33000
variable {P : Solid} {A B C D : Space} {s : ℝ} {t : Plane} {I : Finset Vertex}
variable {a h x y u p q v : ℝ}

lemma separate (H : Vertex → Plane) (i0 : I.Nonempty)
    (n : t∉convexHull ℝ (H '' (↑I : Set Vertex))) :
    ∃ z : Plane, unit z ∧ ∀ i∈I,pay z (H i)<pay z t := by
  classical
  obtain ⟨j,tj⟩ := i0
  let g := fun i => if i∈I then H i else H j
  have no : t ∉ convexHull ℝ (Set.range g) := by
    intro k;apply n
    refine convexHull_mono (Set.range_subset_iff.mpr ?_) k
    intro i;unfold g;split
    · exact ⟨i,by assumption,rfl⟩
    exact ⟨j,tj,rfl⟩
  obtain ⟨z,h⟩ := Panel13.strict_separate no
  have pos : 0<z.1^2+z.2^2 := by
    by_contra! bad
    have p : z.1=0 := sq_eq_zero_iff.mp (by linarith only [bad,sq_nonneg z.1,sq_nonneg z.2])
    have q : z.2=0 := sq_eq_zero_iff.mp (by linarith only [bad,sq_nonneg z.1,sq_nonneg z.2])
    have f := h j;simp [pay,p,q] at f
  let d := √(z.1^2+z.2^2)
  have pd : 0<d := Real.sqrt_pos.mpr pos
  refine ⟨(z.1/d,z.2/d),?_,?_⟩
  · change (z.1/d)^2+(z.2/d)^2=1
    rw [div_pow,div_pow,←add_div,show d^2=_ from Real.sq_sqrt pos.le,div_self pos.ne']
  intro i f
  have k := h i
  rw [show g i=H i by simp [g,f]] at k
  have l (v : Plane) : pay (z.1/d,z.2/d) v=pay z v/d := by simp [pay];ring
  rw [l,l];exact div_lt_div_of_pos_right k pd

def mean (V : Vertex → Plane) : Plane := (1/5:ℝ) • (V 0+V 1+V 2+V 3+V 4)

lemma clearance (W : Center23.wide P) (cd : Ortho2 C D) {z : Plane} (l : unit z) :
    let V := shot C D ∘ P
    ∃ j, (∀ i, pay z (V i)≤pay z (V j)) ∧ pay z (mean V)+0.1436 < pay z (V j) := by
  intro V
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => pay z (V i)) Finset.univ_nonempty
  have top (i : Vertex) : pay z (V i)≤pay z (V j) := h i (Finset.mem_univ _)
  have low : ∃ i, pay z (V i)<pay z (V j)-0.718 := by
    by_contra! no
    have k := W _ (normal cd l) (pay z (V j)-0.718) (pay z (V j)) (by
      intro i
      rw [←Center23.linear]
      exact ⟨no i,top i⟩)
    linarith only [k]
  obtain ⟨i,lt⟩ := low
  have sum : pay z (mean V)=(pay z (V 0)+pay z (V 1)+pay z (V 2)+pay z (V 3)+pay z (V 4))/5 := by
    simp [pay,mean];ring
  refine ⟨j,top,?_⟩
  rw [sum]
  fin_cases i <;>linarith! only [lt,top 0,top 1,top 2,top 3,top 4]

theorem loss (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (small : I.card≤3) (nonempty : I.Nonempty)
    (fit : Triple22.fit (panel (family a h x y u p q v) A B)
      (shot C D ∘ family a h x y u p q v) s) :
    gap (family a h x y u p q v) A B (↑I) (0.1436*(s-1.007)) := by
  let P := family a h x y u p q v
  let H := shot A B ∘ P
  let V := shot C D ∘ P
  obtain ⟨t,w⟩ := fit
  let u0 := t+(s-1.007) • mean V
  have n : ∃ i, (1.007:ℝ) • V i+u0 ∉ opening P A B I := by
    by_contra! k
    have g := four m (s:=1.007) le_rfl (I:=I) ⟨A,B,C,D,ab,cd,u0,k⟩
    omega
  obtain ⟨i,no⟩ := n
  obtain ⟨z,l,r⟩ := separate H nonempty no
  obtain ⟨j,high,mid⟩ := clearance (Center23.central_wide (central m)) cd l
  obtain ⟨k,hk⟩ := Panel13.hits H z
  have support : pay z (s • V j+t)≤Panel13.width H z := Panel13.support (w j) z
  rw [hk] at support
  refine ⟨z,l,k,?_⟩
  intro h hh
  change pay z (H h)+_ < pay z (H k)
  have e := r h hh
  have shift : pay z ((1.007:ℝ) • V i+u0)=
      1.007*pay z (V i)+pay z t+(s-1.007)*pay z (mean V) := by simp [u0,pay];ring
  have f : pay z (s • V j+t)=s*pay z (V j)+pay z t := by simp [pay];ring
  rw [shift] at e
  rw [f] at support
  change (∀ i,pay z (V i)≤pay z (V j)) at high
  change pay z (mean V)+0.1436<pay z (V j) at mid
  linarith only [e,support,high i,mul_le_mul_of_nonneg_left mid.le (sub_nonneg.mpr large)]
#print axioms clearance
#print axioms loss
end Five.Center24
