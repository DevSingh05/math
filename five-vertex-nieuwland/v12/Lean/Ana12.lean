import Ana12Orbit

/-! Equilateral equator with independent, displaced and unequal poles. -/
noncomputable section
namespace Five.Ana12
open Tetra Tetra.Expansion FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000

def model (e x y h u v b : ℝ) : Solid :=
  ![A,B,C,!₂[x,y,-e*h],!₂[u,v,e*b]]

variable {e x y h u v b r t : ℝ}

lemma full (sgn : e^2=1) (ph : 0<h) :
    Meter.Full (model e x y h u v b) := by
  let Q : I → Space := ![A,B,C,!₂[x,y,-e*h]]
  have hh : -e*h ≠ 0 := mul_ne_zero (by intro z;rw [neg_eq_zero] at z;rw [z] at sgn;norm_num at sgn) ph.ne'
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w s0 test
    rw [Finset.weightedVSub_eq_linear_combination _ s0,Fin.sum_univ_four] at test
    rw [Fin.sum_univ_four] at s0
    have d0 := congrArg (fun z : Space => z 0) test
    have d1 := congrArg (fun z : Space => z 1) test
    have d2 := congrArg (fun z : Space => z 2) test
    have z : w 3*(-e*h)=0 := by simpa [Q,A,B,C] using d2
    have last := (mul_eq_zero.mp z).resolve_right hh
    norm_num [Q,A,B,C,last] at d0 d1
    have k : (w 0 - w 1)*T = 0 := by linarith only [d0]
    have l := (mul_eq_zero.mp k).resolve_right (by linarith only [tlo])
    intro i
    fin_cases i <;> simp <;> linarith
  let f : I → Vertex := ![0,1,2,3]
  have row (i) : Q i = model e x y h u v b (f i) := by fin_cases i <;> rfl
  have sub : Set.range Q ⊆ Set.range (model e x y h u v b) :=
    Set.range_subset_iff.mpr fun i => ⟨f i,(row i).symm⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ sub))

lemma passage (sgn : e^2=1) (ph : 0<h) (pb : 0≤b)
    (r0 : 0≤r) (r1 : r≤1/2) (rad : x^2+y^2=r^2)
    (t0 : 0≤t) (t1 : t≤1/2) (off : u^2+v^2 ≤ t^2)
    (h1 : h ≤ 1.0595*(1+r))
    (b1 : 2*t+0.242*b ≤ 1) (b2 : 1.918*t+0.6186*b ≤ 1.089) :
    Witness (model e x y h u v b) S := by
  obtain ⟨p,q,w,l⟩ := choose_side rad
  let P := model e x y h u v b
  let test (z : Space) := shot (E p q) (F p q) z
  have f0 : test A ∈ wall P p q := Five.corner (P:=P) (a:=E p q) (b:=F p q) 0
  have f1 : test B ∈ wall P p q := Five.corner (P:=P) (a:=E p q) (b:=F p q) 1
  have f2 : test C ∈ wall P p q := Five.corner (P:=P) (a:=E p q) (b:=F p q) 2
  have h0 : (a0 ∈ wall P p q ∧ a1 ∈ wall P p q ∧ a2 ∈ wall P p q) ∧
      tri (test A) ∧ tri (test B) ∧ tri (test C) := by
    unfold tri test at *
    rcases base w with ⟨j,k,r⟩|⟨j,k,r⟩|⟨j,k,r⟩ <;> rw [j] at f0 <;>
      rw [k] at f1 <;> rw [r] at f2 <;> simp only [j,k,r] <;> tauto
  refine ⟨E p q,F p q,left (E p q) (F p q) (G e),up (F p q) (G e),delta,host w,ortho w sgn,?_⟩
  intro i
  rw [pose]
  apply panel_mem h0.1
  have m : (p*x-q*y)^2+(q*x+p*y)^2 ≤ r^2 := by rw [polar w,rad]
  have n : (p*u-q*v)^2+(q*u+p*v)^2 ≤ t^2 := by rw [polar w];exact off
  fin_cases i
  · have ge : ⟪G e,A⟫=0 := by simp [G,A,Five.triple]
    change admissible (test A).1 (test A).2 ⟪G e,A⟫
    rw [ge]
    exact equator h0.2.1
  · have ge : ⟪G e,B⟫=0 := by simp [G,B,Five.triple]
    change admissible (test B).1 (test B).2 ⟪G e,B⟫
    rw [ge]
    exact equator h0.2.2.1
  · have ge : ⟪G e,C⟫=0 := by simp [G,C,Five.triple]
    change admissible (test C).1 (test C).2 ⟪G e,C⟫
    rw [ge]
    exact equator h0.2.2.2
  · simpa [model,shot,E,F,G,Five.triple,sub_eq_add_neg,← mul_assoc,← sq,sgn]
      using down r0 m r1 ph.le h1 l
  simpa [model,shot,E,F,G,Five.triple,sub_eq_add_neg,← mul_assoc,← sq,sgn]
    using above t0 n t1 pb b1 b2

theorem asymmetric (sgn : e^2=1) (ph : 0<h) (pb : 0≤b)
    (r0 : 0≤r) (r1 : r≤1/2) (rad : x^2+y^2=r^2)
    (t0 : 0≤t) (t1 : t≤1/2) (off : u^2+v^2 ≤ t^2)
    (h1 : h ≤ 1.0595*(1+r))
    (b1 : 2*t+0.242*b ≤ 1) (b2 : 1.918*t+0.6186*b ≤ 1.089) :
    Meter.Full (model e x y h u v b) ∧
    2509/2491 ≤ number (hull (model e x y h u v b)) ∧
    passes (hull (model e x y h u v b)) Origin.scale := by
  have k := passage sgn ph pb r0 r1 rad t0 t1 off h1 b1 b2
  have f := full (x:=x) (y:=y) (u:=u) (v:=v) (b:=b) sgn ph
  have z := Five.lower f (by norm_num [S]) k
  refine ⟨f,z,Uniform.passes_below f (by linarith only [Origin.scale_interval.1]) ?_⟩
  apply lt_of_lt_of_le _ z
  unfold S;linarith only [Origin.scale_interval.2]
#print axioms asymmetric
end Five.Ana12
