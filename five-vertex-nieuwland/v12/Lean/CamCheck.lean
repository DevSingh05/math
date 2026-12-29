import CamSign

/-! A certificate assigns an affine quaternion to each camera and an
affine translation. Strict signs are checked after clearing denominators. -/
namespace Five.Cam
open Tetra Tetra.Expansion FourVertex Box7.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Camera where
  host : Q J
  plug : Q J
  shift : J × J
  path : Vertex → Vertex
  next : Vertex → Vertex

def D : ℤ := 100000000
def R : ℤ := 100722384
def M : ℤ := 2000000000000

def entry (B : Box) (i : Coord) : J :=
  ⟨B.lo i+B.hi i,fun j => if i=j then B.hi i-B.lo i else 0,0⟩

def points (B : Box) : Vertex → V J :=
  ![![con 0,con 0,con 0],![con M,con 0,con 0],![entry B 0,entry B 1,con 0],
    ![entry B 2,entry B 3,entry B 4],![entry B 5,entry B 6,entry B 7]]

def edge (B : Box) (c : Camera) (i k : Vertex) :=
  let A j := project c.host (points B (c.path j))
  side (con D) (con R) (den c.host) (den c.plug) c.shift
    (A i) (A (c.next i)) (project c.plug (points B k))

def clean (q : Q J) := ∀ i, (q i).e=0
instance (q) : Decidable (clean q) := by unfold clean;infer_instance
def admissible (c : Camera) :=
  clean c.host ∧ clean c.plug ∧ c.shift.1.e=0 ∧ c.shift.2.e=0 ∧
  0 < low (den c.host) ∧ 0 < low (den c.plug)
instance (c) : Decidable (admissible c) := by unfold admissible;infer_instance

def checked (B : Box) (c : Camera) :=
  admissible c ∧ ∀ i k, 0 < low (edge B c i k)
instance (B c) : Decidable (checked B c) := by unfold checked;infer_instance

noncomputable section
variable {x : Shift} {c : Camera} {B : Box}
def Aim (x : Shift) (q : Q J) : Q ℝ := fun i => val x (q i)
def delta (x : Shift) (c : Camera) : Plane := (val x c.shift.1,val x c.shift.2)
def anchored (B : Box) (P : Solid) (x : Shift) :=
  ∀ i, link x (points B i) (fun j => (M:ℝ)*P i j)

lemma camera_link {a : Q J} (e : clean a) : link x a (Aim x a) :=
  fun i => Has.actual _ (e i) _

theorem placement {P : Solid} (u : cube x) (p : anchored B P x) (h : checked B c) :
    Witness P ((R:ℝ)/D) := by
  obtain ⟨⟨a,b,d,f,y,z⟩,ok⟩ := h
  let U := Aim x c.host
  let W := Aim x c.plug
  have lu := camera_link (x:=x) a
  have lw := camera_link (x:=x) b
  have hp : 0 < den U := (den_link u lu).pos u y
  have pp : 0 < den W := (den_link u lw).pos u z
  let S := (fun i => view U (P (c.path i)))
  let t := ((M:ℝ)*D)⁻¹ • delta x c
  refine ⟨_,_,_,_,t,orthogonal U hp,orthogonal W pp,fun k => ?_⟩
  have sub : convexHull ℝ (Set.range S) ⊆ panel P (row (xx U) (den U)) (row (yy U) (den U)) :=
    convexHull_mono (Set.range_subset_iff.mpr fun i => ⟨c.path i,rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro i
  right
  refine ⟨c.next i,?_⟩
  have e : Related x c.shift (delta x c) := ⟨Has.actual _ d x,Has.actual _ f x⟩
  have q := (side_link u (Has.const D x) (Has.const R x) (den_link u lu) (den_link u lw)
    e (project_link u lu (p (c.path i))) (project_link u lu (p (c.path (c.next i))))
    (project_link u lw (p k))).pos u (ok i k)
  rw [proj_id _ _ _ hp,proj_id _ _ _ hp,proj_id _ _ _ pp] at q
  exact sign_id _ _ _ _ _ (by norm_num [M]) (by norm_num [D]) hp pp q
#print axioms placement
end
end Five.Cam
