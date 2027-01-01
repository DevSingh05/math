import Finite24
/-! For each pair of frames, take any valid triangle chart. A finite
list of scalar comparisons suffices. Degenerate point coincidences
are permitted. -/
noncomputable section
namespace Five.Planes24
open Tetra FourVertex Real Tetra.Expansion Normalize23
open Stack23 (polygon vertices)
open Finite24 (test)
open Panel13 (pay)
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000
variable {P : Solid} {s : ℝ} {W D o : Plane} {L : Plane →ₗ[ℝ] Plane}
  {H Y Z : Vertex → Plane}

theorem fixed (p : 0≤s) (k : chart H W D L o) (h : ∀ i, L (Z i)=Y i) :
    Triple22.fit (convexHull ℝ (Set.range H)) Y s ↔ test W D Z s 1 := by
  rw [Finite24.whole p]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨z,j⟩ := k.1.2 (t-o)
    refine ⟨z,fun i => ?_⟩
    specialize m i
    rw [←k.2] at m
    obtain ⟨a,r,u⟩ := m
    change L a+o=s • Y i+t at u
    have f : s • Z i+z=a := by
      apply k.1.1
      rw [map_add,map_smul,h,j,←add_sub_assoc,←u,add_sub_cancel_right]
    rw [f];exact r
  rintro ⟨t,m⟩
  refine ⟨L t+o,fun i => ?_⟩
  rw [←k.2]
  refine ⟨s • Z i+t,m i,?_⟩
  change L (s • Z i+t)+o=_
  rw [map_add,map_smul,h,add_assoc]

def ready (H Y : Vertex → Plane) (s : ℝ) :=
  ∀ W D L o Z, chart H W D L o → (∀ i, L (Z i)=Y i) → test W D Z s 1

theorem iff_ready (g : Panel13.wide H) (p : 0≤s) :
    Triple22.fit (convexHull ℝ (Set.range H)) Y s ↔ ready H Y s := by
  constructor
  · exact fun z _ _ _ _ _ k h => (fixed p k h).mp z
  intro f
  obtain ⟨W,D,L,o,k⟩ := Normalize23.exists_chart g
  choose Z h using fun i => k.1.2 (Y i)
  exact (fixed p k h).mpr (f _ _ _ _ _ k h)

def solution (P : Solid) (s : ℝ) :=
  ∃ A B C D : Space, Ortho2 A B ∧ Ortho2 C D ∧ ready (shot A B ∘ P) (shot C D ∘ P) s

theorem witness (f : Meter.Full P) (p : 0≤s) : Witness P s ↔ solution P s := by
  constructor
  · rintro ⟨A,B,C,D,t,u,v,e⟩
    exact ⟨A,B,C,D,u,v,(iff_ready (Panel13.wide_image f u) p).mp ⟨t,e⟩⟩
  rintro ⟨A,B,C,D,u,v,e⟩
  obtain ⟨t,w⟩ := (iff_ready (Panel13.wide_image f u) p).mpr e
  exact ⟨A,B,C,D,t,u,v,w⟩

theorem at_least (f : Meter.Full P) (p : 0<s) : s ≤ number (hull P) ↔ solution P s := by
  rw [Lift20.exact_scale f p,←Lift20.equivalence,witness f p.le]
#print axioms fixed
#print axioms iff_ready
#print axioms witness
#print axioms at_least
end Five.Planes24
