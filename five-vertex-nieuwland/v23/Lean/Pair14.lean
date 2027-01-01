import Pair14Gate
import Scalene14Host
/-! Two tall poles with independent feet in an arbitrary triangular
equator. Either center the moving edge vertically or align it with
the more displaced pole of the opening. -/
noncomputable section
namespace Five.Pair14
open Tetra Tetra.Expansion FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 30000

def place (K : Set Plane) (a h : ℝ) :=
  ∃ c d m n : ℝ, ∃ v : Plane, Ortho2 !₂[c,d,0] !₂[m,n,0] ∧
    v ∈ K ∧ (S*c+v.1,S*m+v.2) ∈ K ∧
    (S*(c*a+d*h)+v.1,S*(m*a+n*h)+v.2) ∈ K

variable {K : Set Plane} {a h p y t z u l : ℝ}

lemma locate (g : Gate K p t) (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (hh : (1-a)^2+h^2 ≤ 1) (h0 : 0<h)
    (choice : (p ≤ 0.7 ∧ t ≤ 0.7) ∨ 0.7 ≤ p) : place K a h := by
  rcases choice with m|m
  · obtain ⟨b,w,r,v⟩ := untilted g a0 a1 hh h0 m.1 m.2
    refine ⟨0,1,1,0,(b,-S*a),by simp only [Ortho2,Five.triple];norm_num,w,?_,?_⟩
    · convert r using 1;ext <;> simp;ring
    convert v using 1;ext <;> simp;ring
  obtain ⟨w,r⟩ := turn g a0 a1 hh h0 m
  refine ⟨p/root p,3/root p,-(3/root p),p/root p,(0,0),?_,g.o,?_,?_⟩
  · have b := pd p
    simp only [Ortho2,Five.triple]
    split_ands <;> field_simp <;> linarith only [sqd p]
  · simpa using w
  simpa using r

lemma lift_point (g : Gate K p t) (ph : 0<h)
    (j : place K a h) :
    ∃ C D : Space, ∃ w : Plane, Ortho2 C D ∧ ∀ X Y Z : ℝ, Foot a h X Y →
      S • shot C D !₂[X,Y,Z]+w ∈ K := by
  obtain ⟨c,d,m,n,v,q,o,e,j⟩ := j
  let ex := LinearMap.fst ℝ ℝ ℝ
  let ey := LinearMap.snd ℝ ℝ ℝ
  let r := (c • ex+d • ey).prod (m • ex+n • ey)
  let T : Plane →ᵃ[ℝ] Plane := (S • r).toAffineMap + AffineMap.const ℝ Plane v
  have act (x y) : T (x,y) = (S*(c*x+d*y)+v.1,S*(m*x+n*y)+v.2) := rfl
  have H := Convex.affine_preimage T g.cv
  have A : ((0,0):Plane) ∈ T ⁻¹' K := by change T (0,0) ∈ K;simpa [act] using o
  have B : ((1,0):Plane) ∈ T ⁻¹' K := by change T (1,0) ∈ K;simpa [act] using e
  have C : (a,h) ∈ T ⁻¹' K := j
  refine ⟨_,_,v,q,?_⟩
  intro X Y Z k
  have D : Diamond9.band a h X Y := by
    unfold Diamond9.band
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ ph,div_le_iff₀ ph]
    constructor <;> linarith only [k.2.2]
  have G := Diamond9.top H A B C ph k.1 D
  change T (X,Y) ∈ K at G
  rw [act] at G
  convert G using 1
  ext <;> simp only [shot,Five.triple,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

theorem projection (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (hh : (1-a)^2+h^2 ≤ 1) (h0 : 0<h)
    (i : Foot a h p y) (j : Foot a h t z) (hu : 3 ≤ u) (hl : 3 ≤ l) :
    Witness (body a h p y t z u l) S := by
  obtain ⟨b,r,k,sg,g,o⟩ := aperture a h y z hu hl (position h0 a0 a1 i) (position h0 a0 a1 j)
  obtain ⟨C,D,w,q,f⟩ := lift_point g h0 (locate g a0 a1 hh h0 o)
  refine ⟨_,_,C,D,w,camera b sg,q,?_⟩
  intro idx
  fin_cases idx
  · exact f 0 0 0 (by unfold Foot;norm_num;linarith)
  · exact f 1 0 0 (by unfold Foot;norm_num;linarith)
  · exact f a h 0 (by unfold Foot;split_ands <;> linarith)
  · exact f p y (-u) i
  exact f t z l j
theorem full (ph : 0<h) (pu : 0<u) :
    Meter.Full (body a h p y t z u l) := by
  let Q : I → Space := ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[p,y,-u]]
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w s0 test
    rw [Finset.weightedVSub_eq_linear_combination _ s0,Fin.sum_univ_four] at test
    rw [Fin.sum_univ_four] at s0
    have d0 := congrArg (fun z : Space => z 0) test
    have d1 := congrArg (fun z : Space => z 1) test
    have d2 := congrArg (fun z : Space => z 2) test
    have z0 : w 3*(-u)=0 := by simpa [Q] using d2
    have last := (mul_eq_zero.mp z0).resolve_right (neg_ne_zero.mpr pu.ne')
    have t : w 2*h=0 := by simpa [Q,last] using d1
    have prev := (mul_eq_zero.mp t).resolve_right ph.ne'
    have one : w 1=0 := by simpa [Q,last,prev] using d0
    intro i;fin_cases i <;> simp <;> linarith only [last,prev,one,s0]
  let f : I → Vertex := ![0,1,2,3]
  have row (i) : Q i = body a h p y t z u l (f i) := by fin_cases i <;> rfl
  have sub : Set.range Q ⊆ Set.range (body a h p y t z u l) :=
    Set.range_subset_iff.mpr fun i => ⟨f i,(row i).symm⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ sub))


theorem two_tall (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (hh : (1-a)^2+h^2 ≤ 1) (h0 : 0<h)
    (i : Foot a h p y) (j : Foot a h t z) (hu : 3 ≤ u) (hl : 3 ≤ l) :
    Meter.Full (body a h p y t z u l) ∧ 1.01 ≤ number (hull (body a h p y t z u l)) ∧
    passes (hull (body a h p y t z u l)) Origin.scale := by
  have hP : Meter.Full (body a h p y t z u l) := full h0 (by linarith)
  have k := Five.lower hP (by norm_num [S]) (projection a0 a1 hh h0 i j hu hl)
  unfold S at k
  exact ⟨hP,k,Uniform.passes_below hP (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩
#print axioms projection
#print axioms two_tall
end Five.Pair14
