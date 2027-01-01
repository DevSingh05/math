import Normalize23
/-! The linear inequalities with separate pole fractions are exact
for every pair of views of a full-dimensional five-point hull. -/
noncomputable section
namespace Five.Full23
open Tetra FourVertex Real Tetra.Expansion Stack23
open Normalize23 (chart)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 30000

def test (H Y : Vertex → Plane) :=
  ∃ W D L o Z, chart H W D L o ∧ (∀ i, L (Z i)=Y i) ∧ Free23.free 0 1 W D Z

theorem fixed {H Y : Vertex → Plane} (g : Panel13.wide H) :
    (∃ t : Plane, ∀ i, Y i+t∈convexHull ℝ (Set.range H)) ↔ test H Y := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨W,D,L,o,k⟩ := Normalize23.exists_chart g
    choose Z h using fun i => k.1.2 (Y i)
    obtain ⟨z,j⟩ := k.1.2 (t-o)
    refine ⟨W,D,L,o,Z,k,h,(Free23.full zero_lt_one).mp ⟨z,?_⟩⟩
    intro i
    specialize m i
    rw [←k.2] at m
    obtain ⟨a,r,u⟩ := m
    change L a+o=Y i+t at u
    have f : Z i+z=a := by
      apply k.1.1
      rw [map_add,h,j,←add_sub_assoc,←u,add_sub_cancel_right]
    rw [f];exact r
  rintro ⟨W,D,L,o,Z,k,h,m⟩
  obtain ⟨t,s⟩ := (Free23.full zero_lt_one).mpr m
  refine ⟨L t+o,fun i => ?_⟩
  rw [←k.2]
  refine ⟨Z i+t,s i,?_⟩
  change L (Z i+t)+o=_
  rw [map_add,h,add_assoc]

def solution (P : Solid) (s : ℝ) :=
  ∃ a b c d : Space, Ortho2 a b ∧ Ortho2 c d ∧
    test (fun i => shot a b (P i)) (fun i => s • shot c d (P i))

theorem fits {P : Solid} (f : Meter.Full P) (s : ℝ) :
    Witness P s ↔ solution P s := by
  constructor
  · rintro ⟨a,b,c,d,t,k,o,e⟩
    exact ⟨a,b,c,d,k,o,(fixed (Panel13.wide_image f k)).mp ⟨t,e⟩⟩
  rintro ⟨a,b,c,d,k,o,e⟩
  obtain ⟨t,z⟩ := (fixed (Panel13.wide_image f k)).mpr e
  exact ⟨a,b,c,d,t,k,o,z⟩

theorem at_least {P : Solid} {s : ℝ} (f : Meter.Full P) (p : 0<s) :
    s ≤ number (hull P) ↔ solution P s := by
  rw [Lift20.exact_scale f p,←Lift20.equivalence,fits f]
#print axioms fixed
#print axioms fits
#print axioms at_least
end Five.Full23
