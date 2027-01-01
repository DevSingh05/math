import Map27
/-! For each of three tetrahedra use one moving view and one
opening. The shifts and segment coefficients may vary. -/
noncomputable section
namespace Five.Prism27
open Tetra FourVertex Real Tetra.Expansion Segment23 Opening23 Map27
open Oblique14 (family)
open Bulk20 (Box contains)
open Prism26 (roots)
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

def fits (V : View) (K : Set Plane) (P : Solid) :=
  ∃ t : Plane, ∀ n, image V (P n)+t∈K

def slab (B : Box) (i : Fin 3) :=
  ∃ (v : View) (m : ℝ), ∀ j, ∃ k : Cut, k.cam=v ∧ k.mass=m ∧
    let z := roots i j
    Box23.active k B (b z) (c z) (r z)

def covers (B : Box) := ∀ i, slab B i
variable {a h d e t x y u p q v : ℝ} {B : Box} {i : Fin 3} {z : Prism26.V}

lemma average (V : View) {K : Set Plane} (cv : Convex ℝ K)
    (s : ∀ j, fits V K (pts a h d e t (roots i j)))
    (m : z∈convexHull ℝ (Set.range (roots i))) :
    fits V K (pts a h d e t z) := by
  choose S g using s
  obtain ⟨w,o,f,l⟩ := Prism26.weights m
  refine ⟨∑ j,w j • S j,fun n => ?_⟩
  have v : (∑ j,w j • (image V (pts a h d e t (roots i j) n) + S j)) ∈ K := cv.sum_mem (fun j _ => o j) f (fun j _ => g j n)
  simp only [smul_add,Finset.sum_add_distrib] at v
  have eq : ∑ j, w j • image V (pts a h d e t (roots i j) n) = image V (pts a h d e t z n) := by
    rw [←Map27.combine a h d e t f l n]
    ext <;> simp [Fin.sum_univ_four,image] <;> ring
  rw [eq] at v
  exact v

theorem localFit (loc : contains B a h d e t) (ph : 0<h) (s : slab B i)
    (m : z∈convexHull ℝ (Set.range (roots i))) :
    ∃ (V : View) (l : ℝ), fits V (aperture a h l (drift V d e t)) (pts a h d e t z) := by
  obtain ⟨V,l,g⟩ := s
  refine ⟨V,l,average V (Weights24.Shape.convex _ _ _ _) ?_ m⟩
  intro j
  obtain ⟨k,rfl,rfl,o⟩ := g j
  let Y := roots i j
  have d0 : room a h k.mass (aim (Grid16.point a h d e t (b Y) (c Y) (r Y)) k (drift k.cam d e t)) := by
    rw [←Cost23.link]
    exact fun x y z => sub_nonpos.mp (Box23.interpolate loc (corners i j).1 o x y z)
  obtain ⟨w,q⟩ := (translation ph).mp d0
  rw [endpoint]
  refine ⟨w,fun n => ⟨k.w n,(k.inside n).1,(k.inside n).2,?_⟩⟩
  rw [add_sub_right_comm]
  exact q n

theorem witness (k : Chord15.Cross a h x y u p q v)
    (loc : contains B a h (p-x) (q-y) (u+v)) (s : covers B) :
    Witness (family a h x y u p q v) Grid16.trial := by
  obtain ⟨α,β,j,o,l,d,f,g⟩ := Grid16.product k
  obtain ⟨i,z,mem,e⟩ := domain o l ⟨d.le,f.le⟩ a h (p-x) (q-y) (u+v)
  obtain ⟨V,t,r⟩ := localFit loc k.ph (s i) mem
  rw [e,g] at r
  obtain ⟨w,h0⟩ := r
  let P := family a h x y u p q v
  refine ⟨V.a,V.b,V.c,V.d,shot V.a V.b (onPlane w)+t • shot V.a V.b (P 3),V.host,V.plug,?_⟩
  intro n
  rw [V.moving,←add_assoc,←Segment23.linear]
  exact Segment23.inside V k.ph (h0 n)

theorem lower (k : Chord15.Cross a h x y u p q v)
    (loc : contains B a h (p-x) (q-y) (u+v)) (s : covers B) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) :=
  Five.lower (Oblique14.full k.ph k.pu) Grid16.tpos (witness k loc s)
#print axioms average
#print axioms localFit
#print axioms witness
#print axioms lower
end Five.Prism27
