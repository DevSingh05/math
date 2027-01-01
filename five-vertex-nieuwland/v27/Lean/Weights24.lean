import Weights24Palette
/-! Five independent weights are necessary in one rational pair of
views even at unit scale. The exact optimum exceeds the trial scale.
The statement concerns the inner opening of the specified form. -/
noncomputable section
namespace Five.Weights24
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 29000

variable {t s l u v : ℝ} {w : Vertex → ℝ}

def holds (t s : ℝ) : Prop :=
  ∃ l : ℝ, 0≤l ∧ l≤1 ∧ ∃ d : Plane, ∀ i, s • shot first second (P t i)+d ∈
    Segment23.aperture (1/2) ((30+t)/40) l (chord t)

lemma equivalent : holds t s ↔ ∃ l u v w, Fits t s l u v w := by
  constructor
  · rintro ⟨b,p,q,⟨x,y⟩,g⟩
    refine ⟨b,40*x,40*y,(geometry).mpr ⟨p,q,?_⟩⟩
    convert g using 1
    ring_nf
  rintro ⟨b,x,y,m,g⟩
  exact ⟨b,g.low,g.high,_,(geometry.mp ⟨m,g⟩).2.2⟩

theorem optimal (p : 0<t) (h : t≤1) :
    IsGreatest {s | holds t s} (best t) := by
  refine ⟨equivalent.mpr ⟨_,_,_,_,achieved p h⟩,?_⟩
  intro s hs
  obtain ⟨l,u,v,w,e⟩ := equivalent.mp hs
  exact upper p e

theorem cardinal (p : 0<t) (h : t≤1) (a : 1≤s) (g : Fits t s l u v w) :
    Set.ncard (Set.range w)=5 := by
  simpa [Vertex] using Set.ncard_range_of_injective (distinct p h a g)

/-- Put the inner placement back into the full host by translating
it by the common mass times the lower pole. -/
theorem transfer (p : 0<t) (f : holds t s) : Witness (P t) s := by
  obtain ⟨l,_,_,d,g⟩ := f
  refine ⟨horizontal,vertical,first,second,d+l • shot horizontal vertical (P t 3),
    (frames t).1,(frames t).2.1,?_⟩
  intro i
  let q := s • shot first second (P t i)+d
  obtain ⟨z,lo,hi,m⟩ := g i
  let r := q-z • chord t
  have bound : 0≤r.2 ∧ (1/2)*r.2≤((30+t)/40)*r.1 ∧
      ((30+t)/40)*r.1+(1-1/2)*r.2≤((30+t)/40)*(1-l) := m
  let Z := Segment23.onPlane r + l • P t 3 + z • (P t 4-P t 3)
  have mem : Z∈hull (P t) := by
    exact Segment23.blend (x:=-50/40) (y:=15/40) (u:=t/40)
      (p:=90/40) (q:=(15+t)/40) (v:=t/40) (a:=1/2) (h:=(30+t)/40)
      (X:=r.1) (Y:=r.2) (by linarith) lo hi bound.1 bound.2.1 bound.2.2
  have eq : shot horizontal vertical Z = q+l • shot horizontal vertical (P t 3) := by
    ext <;> simp only [shot,Shadow9.dot] <;>
      simp [horizontal,vertical,Z,Segment23.onPlane,P,family,r,chord] <;> ring
  rw [←add_assoc,show s • shot first second (P t i)+d=q from rfl,←eq]
  exact Swivel.shot_hull (P t) horizontal vertical Z mem

theorem witness (p : 0<t) (h : t≤1) :
    Meter.Full (P t) ∧ Passage5.Extreme (P t) ∧
    IsGreatest {s | holds t s} (best t) ∧
    Grid16.trial < best t ∧ best t ≤ number (hull (P t)) ∧
    ∀ s l u v w, 1≤s → Fits t s l u v w → Function.Injective w := by
  have g := (optimal p h).1
  exact ⟨full p,extreme p h,optimal p h,(bounds p h).2.1,
    Five.lower (full p) (lt_trans zero_lt_one (bounds p h).1) (transfer p g),
    fun _ _ _ _ _ => distinct p h⟩

theorem unit_parameter :
    IsGreatest {s | holds 1 s} (1200/1189) ∧
    Grid16.trial < (1200:ℝ)/1189 ∧ 1200/1189 ≤ number (hull (P 1)) := by
  have k := witness (t:=1) zero_lt_one le_rfl
  exact (show best 1=1200/1189 by norm_num [best]) ▸
    (show IsGreatest {s | holds 1 s} (best 1) ∧ Grid16.trial<best 1 ∧
      best 1≤number (hull (P 1)) from ⟨k.2.2.1,k.2.2.2.1,k.2.2.2.2.1⟩)

#print axioms cardinal
#print axioms optimal
#print axioms transfer
#print axioms witness
#print axioms unit_parameter
#print axioms no_palette
end Five.Weights24
