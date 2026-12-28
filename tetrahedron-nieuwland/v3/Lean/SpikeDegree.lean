import SpikeReal

/-! The three matrix invariants have degree at most two along either
coordinate of each support chart. The determinant expansion uses the
adjugate and a cross product to display the cancellation explicitly. -/
noncomputable section
namespace Tetra.Spike
namespace Degree
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

/-- The symmetric perturbation C + t(vwᵀ+wvᵀ) + t² e vvᵀ. -/
def pencil (C : Six ℝ) (v w : Tri ℝ) (e t : ℝ) : Six ℝ :=
  ⟨C.x+t*(v.x*w.x+v.x*w.x)+t^2*e*v.x*v.x,
   C.y+t*(v.y*w.y+v.y*w.y)+t^2*e*v.y*v.y,
   C.z+t*(v.z*w.z+v.z*w.z)+t^2*e*v.z*v.z,
   C.u+t*(v.y*w.z+v.z*w.y)+t^2*e*v.y*v.z,
   C.v+t*(v.z*w.x+v.x*w.z)+t^2*e*v.z*v.x,
   C.w+t*(v.x*w.y+v.y*w.x)+t^2*e*v.x*v.y⟩

def bilinear (C : Six ℝ) (a b : Tri ℝ) : ℝ :=
  C.x*a.x*b.x+C.y*a.y*b.y+C.z*a.z*b.z +
  C.u*(a.y*b.z+a.z*b.y)+C.v*(a.z*b.x+a.x*b.z)+C.w*(a.x*b.y+a.y*b.x)

def cross (v w : Tri ℝ) : Tri ℝ :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩

def adj (C : Six ℝ) : Six ℝ :=
  ⟨C.y*C.z-C.u^2,C.z*C.x-C.v^2,C.x*C.y-C.w^2,
   C.v*C.w-C.x*C.u,C.w*C.u-C.y*C.v,C.u*C.v-C.z*C.w⟩

theorem quad_trace (C : Six ℝ) (v w : Tri ℝ) (e : ℝ) :
    quadratic (fun t => (forms (pencil C v w e t)).x) := by
  refine ⟨(forms C).x,-2*dot3 v w,-e*dot3 v v,?_⟩
  intro t
  simp only [forms,pencil,dot3]
  ring

theorem quad_sigma (C : Six ℝ) (v w : Tri ℝ) (e : ℝ) :
    quadratic (fun t => (forms (pencil C v w e t)).y) := by
  let a := cross v w
  let g := C.x+C.y+C.z
  refine ⟨(forms C).y,2*(g*dot3 v w-bilinear C v w),
    e*(g*dot3 v v-bilinear C v v)-dot3 a a,?_⟩
  intro t
  simp only [a,g,forms,pencil,dot3,bilinear,cross]
  ring

theorem quad_det (C : Six ℝ) (v w : Tri ℝ) (e : ℝ) :
    quadratic (fun t => (forms (pencil C v w e t)).z) := by
  let a := cross v w
  refine ⟨(forms C).z,2*bilinear (adj C) v w,
    e*bilinear (adj C) v v-bilinear C a a,?_⟩
  intro t
  simp only [a,forms,pencil,bilinear,cross,adj]
  ring

def shift (a u : Tri ℝ) (v t : ℝ) : Tri ℝ :=
  ⟨a.x+t*v*u.x,a.y+t*v*u.y,a.z+t*v*u.z⟩

def vary (A : Net ℝ) (u v : Tri ℝ) (t : ℝ) : Net ℝ :=
  ⟨shift A.x u v.x t,shift A.y u v.y t,shift A.z u v.z t⟩

theorem shift_entry (m : ℝ) (a b u : Tri ℝ) (v w t : ℝ) (diag : Bool) :
    entry m (shift a u v t) (shift b u w t) diag =
      entry m a b diag + t*(v*form m b u+w*form m a u) + t^2*form m u u*v*w := by
  simp only [entry,form,sum3,dot3,shift]
  ring

theorem vary_data (m : ℝ) (A : Net ℝ) (u v : Tri ℝ) (t : ℝ) :
    realData m (vary A u v t) = pencil (realData m A) v
      ⟨form m A.x u,form m A.y u,form m A.z u⟩ (form m u u) t := by
  simp only [realData,vary,shift_entry,pencil]

def line (C : ℝ → I → Row) : Prop :=
  ∃ (A : I → Row) (d f : Row), ∀ t i j, C t i j = A i j + t*d i*f j

theorem varies (C : ℝ → I → Row) (h : line C) :
    ∃ A u v, ∀ t, scaled (C t) = vary A u v t := by
  obtain ⟨A,d,f,eq⟩ := h
  refine ⟨scaled A,⟨4*(d 0-d 3),4*(d 1-d 3),4*(d 2-d 3)⟩,
      ⟨f 0,f 1,f 2⟩,?_⟩
  intro t
  simp only [scaled,columns,col,eq,vary,shift]
  congr 1 <;> congr 1 <;> ring

theorem polynomial (m : ℝ) (C : ℝ → I → Row) (h : line C) :
    quadratic (fun t => (forms (residual m (C t))).x) ∧
    quadratic (fun t => (forms (residual m (C t))).y) ∧
    quadratic (fun t => (forms (residual m (C t))).z) := by
  obtain ⟨A,u,v,eq⟩ := varies C h
  simp only [residual,eq,vary_data]
  exact ⟨quad_trace _ _ _ _,quad_sigma _ _ _ _,quad_det _ _ _ _⟩

/-- Along a coordinate line only a single row varies. The two face
parameters may occur in the same row, which still varies affinely. -/
theorem along_x (t : Pattern) (y : ℝ) : line (fun x => chart t x y) := by
  let k : I := match t with
    | .top .. => 3
    | .pair .. => 2
    | .middle3 .. => 2
    | .twins .. => 1
  refine ⟨chart t 0 y,atom k,fun j => chart t 1 y k j-chart t 0 y k j,?_⟩
  intro x i j
  cases t <;> fin_cases i <;>
    norm_num [k,chart,layout,atom] <;> simp only [faceRow,edgeRow] <;> ring

theorem along_y (t : Pattern) (x : ℝ) : line (fun y => chart t x y) := by
  let k : I := match t with
    | .top .. => 3
    | .pair .. => 3
    | .middle3 .. => 2
    | .twins .. => 2
  refine ⟨chart t x 0,atom k,fun j => chart t x 1 k j-chart t x 0 k j,?_⟩
  intro y i j
  cases t <;> fin_cases i <;>
    norm_num [k,chart,layout,atom] <;> simp only [faceRow,edgeRow] <;> ring

end Degree

theorem degree (m : ℝ) (t : Pattern) : degreeOK m t := by
  have x (z : ℝ) := Degree.polynomial m _ (Degree.along_y t z)
  have y (z : ℝ) := Degree.polynomial m _ (Degree.along_x t z)
  exact ⟨⟨fun z => (x z).1,fun z => (y z).1⟩,
         ⟨fun z => (x z).2.1,fun z => (y z).2.1⟩,
         ⟨fun z => (x z).2.2,fun z => (y z).2.2⟩⟩

#print axioms degree
end Tetra.Spike
