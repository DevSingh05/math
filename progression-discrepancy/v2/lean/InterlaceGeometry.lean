import InterlaceData

/- Integer enumeration of the strip parameters and planar candidates.
   The geometric reduction to these intersections is a separate argument. -/
namespace InterlaceGeometry
open InterlaceData
abbrev Param := Int × Int × Int
abbrev Plane := Int × Int × Int × Int

def T : Int := 7071070000
def half : Int := 5000000000

def parameters : List Param :=
[
  (0, 0, -5000000000),
  (0, 0, 0),
  (0, 0, 2071070000),
  (0, 0, 7071070000),
  (0, 0, 9142140000),
  (0, 0, 14142140000),
  (0, 2071070000, 2071070000),
  (0, 2071070000, 9142140000),
  (0, 5000000000, 0),
  (0, 5000000000, 7071070000),
  (0, 7071070000, -5000000000),
  (0, 7071070000, 0),
  (0, 7071070000, 2071070000),
  (0, 7071070000, 7071070000),
  (0, 7071070000, 9142140000),
  (0, 7071070000, 14142140000),
  (2071070000, 0, 2071070000),
  (2071070000, 0, 9142140000),
  (2071070000, 2071070000, 2071070000),
  (2071070000, 2071070000, 4142140000),
  (2071070000, 2071070000, 9142140000),
  (2071070000, 5000000000, 2071070000),
  (2071070000, 5000000000, 7071070000),
  (2071070000, 7071070000, 2071070000),
  (2071070000, 7071070000, 9142140000),
  (5000000000, 0, 0),
  (5000000000, 0, 7071070000),
  (5000000000, 2071070000, 2071070000),
  (5000000000, 2071070000, 7071070000),
  (5000000000, 5000000000, 0),
  (5000000000, 5000000000, 5000000000),
  (5000000000, 5000000000, 7071070000),
  (5000000000, 7071070000, 0),
  (5000000000, 7071070000, 7071070000),
  (7071070000, 0, -5000000000),
  (7071070000, 0, 0),
  (7071070000, 0, 2071070000),
  (7071070000, 0, 7071070000),
  (7071070000, 0, 9142140000),
  (7071070000, 0, 14142140000),
  (7071070000, 2071070000, 2071070000),
  (7071070000, 2071070000, 9142140000),
  (7071070000, 5000000000, 0),
  (7071070000, 5000000000, 7071070000),
  (7071070000, 7071070000, -5000000000),
  (7071070000, 7071070000, 0),
  (7071070000, 7071070000, 2071070000),
  (7071070000, 7071070000, 7071070000),
  (7071070000, 7071070000, 9142140000),
  (7071070000, 7071070000, 14142140000)]

def edges : List Point := [(0, 0), (1, 0), (0, T)]
def planes : List Plane :=
  [(1,0,0,0), (1,0,0,T), (0,1,0,0), (0,1,0,T)] ++
  edges.flatMap fun p => edges.flatMap fun q =>
    [0,half].map fun d => (-p.1,-q.1,1,p.2+q.2-d)

def det (x y z : Param) : Int :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) + x.2.1*(y.2.2*z.1-y.1*z.2.2) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

def feasible (p : Param) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 ≤ T ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ T ∧
          -half ≤ p.2.2 ∧ p.2.2 ≤ 2*T)

/-- In each nonsingular case the determinant has absolute value one,
    so multiplying the Cramer numerators by it gives the solution. -/
def cover (p q r : Plane) : Bool :=
  let a := (p.1, q.1, r.1)
  let b := (p.2.1, q.2.1, r.2.1)
  let c := (p.2.2.1, q.2.2.1, r.2.2.1)
  let d := (p.2.2.2, q.2.2.2, r.2.2.2)
  let k := det a b c
  let s := (k*det d b c, k*det a d c, k*det a b d)
  k == 0 || ((k == 1 || k == -1) && (!feasible s || parameters.contains s))

def candidates (p : Param) : List Point :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  let x := [0,a,T]
  let y := [0,b,T]
  let z := [c,c+half]
  let grid := x.flatMap fun u => y.map fun v => (u,v)
  let left := x.flatMap fun u => z.map fun s => (u,s-u)
  let right := y.flatMap fun v => z.map fun s => (s-v,v)
  ((grid ++ left ++ right).filter fun w =>
    decide (0 ≤ w.1 ∧ w.1 ≤ T ∧ 0 ≤ w.2 ∧ w.2 ≤ T ∧
            c ≤ w.1+w.2 ∧ w.1+w.2 ≤ c+half)).map fun w => (w.1-a,w.2-b)

def matchesRow (p : Param) (R : Row) : Bool :=
  let pts := candidates p
  R.h == p.2.2-p.1-p.2.1 &&
    pts.all R.points.contains && R.points.all pts.contains

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem intersections :
    (planes.all fun p => planes.all fun q => planes.all (cover p q)) = true := by
  decide +kernel

theorem planar :
    (parameters.all fun p => rows.any (matchesRow p)) = true := by
  decide +kernel

theorem all_points {p : Param} (hp : p ∈ parameters) :
    ∃ R ∈ rows, R.h = p.2.2-p.1-p.2.1 ∧
      ∀ x ∈ candidates p, x ∈ R.points := by
  obtain ⟨R,hr,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp planar p hp)
  simp only [matchesRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨R,hr,h.1.1,h.1.2⟩

end InterlaceGeometry
