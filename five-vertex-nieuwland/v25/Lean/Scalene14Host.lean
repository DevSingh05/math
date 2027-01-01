import Scalene14Cross
/-! A narrow equator and two points on a common normal.
Normalize one equatorial edge to length one. No constraint on the
relative heights is needed. -/
noncomputable section
namespace Five.Scalene14
open Tetra Tetra.Expansion Real FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

theorem from_widths (P : Solid) (a b c d : Space) (x l D h k s : ℝ)
    (ph : Ortho2 a b) (pg : Ortho2 c d)
    (o : ((0,0):Plane) ∈ panel P a b) (r : ((1,0):Plane) ∈ panel P a b)
    (lo : (x,l) ∈ panel P a b) (hi : (x,l+D) ∈ panel P a b)
    (pos : 0 < D) (hp : 0 < h) (pk : 0<k) (ps : 0<s) (sm : s*(k+h) ≤ 1)
    (u : ∀ i j, ⟪c,P i⟫-⟪c,P j⟫ ≤ h)
    (v : ∀ i j, ⟪d,P i⟫-⟪d,P j⟫ ≤ k*D) :
    Witness P s := by
  obtain ⟨i,_,yi⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪c,P i⟫) Finset.univ_nonempty
  obtain ⟨j,_,yj⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪d,P i⟫) Finset.univ_nonempty
  let α := 1-s*k
  let β := s*k
  have pa : 0 < α := by unfold α;linarith [mul_pos ps hp]
  have pb : 0 < β := by unfold β;positivity
  let t : Plane := (β*x-s*⟪c,P i⟫,β*l-s*⟪d,P j⟫)
  refine ⟨a,b,c,d,t,ph,pg,?_⟩
  intro n
  have fit := Rod.Seven.blend (convex_convexHull ℝ _) x l D (s*(⟪c,P n⟫-⟪c,P i⟫))
    (s*(⟪d,P n⟫-⟪d,P j⟫)) α β o r lo hi pos pa pb (by unfold α β;ring)
    (mul_nonneg ps.le (sub_nonneg.mpr (yi n (Finset.mem_univ _))))
    (by unfold α; linarith only [mul_le_mul_of_nonneg_left (u n i) ps.le,sm])
    (mul_nonneg ps.le (sub_nonneg.mpr (yj n (Finset.mem_univ _))))
    (by unfold β; linarith only [mul_le_mul_of_nonneg_left (v n j) ps.le])
  have e : s • shot c d (P n)+t =
      (β*x+s*(⟪c,P n⟫-⟪c,P i⟫),β*l+s*(⟪d,P n⟫-⟪d,P j⟫)) := by
    ext <;> simp [t,shot] <;> ring
  rw [e]
  exact fit


def body (a h x y u l : ℝ) : Solid :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[x,y,-u],!₂[x,y,l]]

def E : Space := !₂[1,0,0]
def F : Space := !₂[0,1,0]
def G : Space := !₂[0,0,1]
def sight (P : Solid) (a : Space) : Row := fun i => ⟪a,P i⟫

structure Valid (a h x y u l : ℝ) : Prop where
  ph : 0 < h
  pu : 0 < u
  pl : 0 < l
  ra : 0 ≤ a ∧ a ≤ 1
  rx : 0 ≤ x ∧ x ≤ 1
  ry : 0 ≤ y ∧ y ≤ h

variable {a h x y u l : ℝ}
theorem full (ph : 0<h) (pu : 0<u) :
    Meter.Full (body a h x y u l) := by
  let Q : I → Space := ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[x,y,-u]]
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w s0 test
    rw [Finset.weightedVSub_eq_linear_combination _ s0,Fin.sum_univ_four] at test
    rw [Fin.sum_univ_four] at s0
    have d0 := congrArg (fun z : Space => z 0) test
    have d1 := congrArg (fun z : Space => z 1) test
    have d2 := congrArg (fun z : Space => z 2) test
    have z : w 3*(-u)=0 := by simpa [Q] using d2
    have last := (mul_eq_zero.mp z).resolve_right (neg_ne_zero.mpr pu.ne')
    have t : w 2*h=0 := by simpa [Q,last] using d1
    have prev := (mul_eq_zero.mp t).resolve_right ph.ne'
    have one : w 1=0 := by simpa [Q,last,prev] using d0
    intro i;fin_cases i <;> simp <;> linarith only [last,prev,one,s0]
  let f : I → Vertex := ![0,1,2,3]
  have row (i) : Q i = body a h x y u l (f i) := by fin_cases i <;> rfl
  have sub : Set.range Q ⊆ Set.range (body a h x y u l) :=
    Set.range_subset_iff.mpr fun i => ⟨f i,(row i).symm⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ sub))

def opening (P : Solid) (D : ℝ) :=
  ∃ b : Space, ∃ x g : ℝ, Ortho2 E b ∧
    ((0,0):Plane) ∈ panel P E b ∧ ((1,0):Plane) ∈ panel P E b ∧
    (x,g) ∈ panel P E b ∧ (x,g+D) ∈ panel P E b

theorem horizontal (v : Valid a h x y u l) : opening (body a h x y u l) h := by
  let P := body a h x y u l
  have z (i : Vertex) : shot E F (P i) ∈ panel P E F := Five.corner i
  have o : ((0,0):Plane) ∈ panel P E F := by simpa [P,E,F,body,shot,triple] using z 0
  have r : ((1,0):Plane) ∈ panel P E F := by have v := z 1;change shot E F E ∈ _ at v;simp only [shot,E,F,triple] at v;norm_num at v;exact v
  refine ⟨F,a,0,by simp only [E,F,Ortho2,triple];norm_num,o,r,?_,?_⟩
  · have k := (convex_convexHull ℝ _) o r (sub_nonneg.mpr v.ra.2) v.ra.1 (by ring)
    simpa [P,panel,Prod.smul_mk,Prod.mk_add_mk] using k
  simpa [P,E,F,body,shot,triple] using z 2

theorem vertical (a h x y u l : ℝ) : opening (body a h x y u l) (u+l) := by
  let P := body a h x y u l
  have z (i : Vertex) : shot E G (P i) ∈ panel P E G := Five.corner i
  refine ⟨G,x,-u,by simp only [E,G,Ortho2,triple];norm_num,?_,?_,?_,?_⟩
  · simpa [P,E,G,body,shot,triple] using z 0
  · have v := z 1;change shot E G E ∈ _ at v;simp only [shot,E,G,triple] at v;norm_num at v;exact v
  · simpa [P,E,G,body,shot,triple] using z 3
  rw [show -u+(u+l)=l by ring]
  simpa [P,E,G,body,shot,triple] using z 4

theorem long (v : Valid a h x y u l) :
    opening (body a h x y u l) (max h (u+l)) := by
  rcases le_total h (u+l) with k|k
  · rw [max_eq_right k];exact vertical _ _ _ _ _ _
  rw [max_eq_left k];exact horizontal v

theorem pack {P : Solid} {R D H K : ℝ} {c d : Space}
    (he : opening P D) (pd : 0<D)
    (dirs : Ortho2 c d) (p : 0<H) (q : 0<K)
    (room : H+K/D ≤ cost R h)
    (hi : span (sight P c) H) (lo : span (sight P d) K) :
    Witness P (1/cost R h) := by
  obtain ⟨b,p0,g,o,r,f,v,w⟩ := he
  have pk := div_pos q pd
  have ps : 0 < cost R h := lt_of_lt_of_le (add_pos p pk) room
  apply from_widths P E b c d p0 g D H (K/D) _ o dirs r f v w pd p pk (by positivity) _ hi
  · rwa [div_mul_cancel₀ _ pd.ne']
  rw [add_comm (K/D) H]
  exact (mul_le_mul_of_nonneg_left room (by positivity : 0 ≤ 1/cost R h)).trans
    (one_div_mul_cancel ps.ne').le

#print axioms full
#print axioms pack
end Five.Scalene14
