import Prism27
/-! A rational subfamily with the equator as the host and a
freely tilted moving frame. The test is evaluated only at the
four parameter corners assigned to each frame. -/
namespace Five.Lens27
open Tetra FourVertex Tetra.Expansion Real Box7 Segment23 Opening23
set_option maxHeartbeats 7500000
set_option maxRecDepth 33000

structure Lens where
  A : Fin 3 → ℚ
  B : Fin 3 → ℚ

def px (v : Lens) (j : Fin 3) : ℚ × ℚ :=
  (697/692*v.A j,697/692*v.B j)

def dataQ (a h d e t b c r : ℚ) : Vertex → Fin 3 → ℚ :=
  ![![0,0,0],![1,0,0],![a,h,0],![b+a*c-r*d,h*c-r*e,-(r*t)],
    ![b+a*c+(1-r)*d,h*c+(1-r)*e,(1-r)*t]]

def ray (v : Lens) (a h d e t b c r : ℚ) (i : Vertex) :=
  let Y := dataQ a h d e t b c r i
  Y 0 • px v 0 + Y 1 • px v 1 + Y 2 • px v 2

def peak (f : Vertex → ℚ) := max (max (f 0) (f 1)) (max (f 2) (max (f 3) (f 4)))

def cost (v : Lens) (a h d e t b c r : ℚ) :=
  let Y := ray v a h d e t b c r
  peak (fun i => -(Y i).2) + peak (fun i => a*(Y i).2-h*(Y i).1) +
    peak (fun i => h*(Y i).1+(1-a)*(Y i).2)

def tax (v : Lens) := (|(px v 0).2|+|(px v 1).1|)*(1/512)^2

noncomputable section
def view (v : Lens) (o : orthoQ v.A v.B) : View where
  a := !₂[1,0,0]
  b := !₂[0,1,0]
  c := embed v.A
  d := embed v.B
  X := transQ (px v 0)
  p := transQ (px v 1)
  q := transQ (px v 2)
  U := 0
  host := by norm_num only [Ortho2,Five.triple];norm_num
  plug := (orthoQ_iff _ _).mp o
  project := by intro Z;ext <;> simp [shot,Shadow9.dot,onPlane,flatten]
  moving := by
    intro Z
    ext <;> simp [Grid16.trial,shot,Shadow9.dot,onPlane,transQ,px,embed] <;> ring

def cut (v : Lens) (o : orthoQ v.A v.B) : Cut where
  cam := view v o
  mass := 0
  w := fun _ => 0
  inside := fun _ => ⟨le_rfl,le_rfl⟩
  cap := zero_lt_one

lemma maxval (f : Vertex → ℚ) (i : Vertex) : f i ≤ peak f := by
  fin_cases i <;> simp [peak,le_max_iff]

variable {v : Lens} {a h d e t b c r : ℚ}
lemma eqn (o : orthoQ v.A v.B) (i : Vertex) (g : (1-c)*b=b) :
    Cost23.target (cut v o) a h d e t b c r i =
      transQ (ray v a h d e t b c r i) := by
  rw [Cost23.link]
  have s : (1-(c:ℝ))*b=b := by exact_mod_cast g
  fin_cases i <;> ext <;> simp [cut,view,aim,Grid16.point,Grid16.crossing,
    Oblique14.family,image,transQ,ray,dataQ,s] <;> ring_nf <;> simp

theorem charge (o : orthoQ v.A v.B) (g : (1-c)*b=b) (l : cost v a h d e t b c r+tax v≤h)
    (i j k : Vertex) :
    Cost23.bill (cut v o) i j k a h d e t b c r + (↑(tax v):ℝ)≤0 := by
  let Y := ray v a h d e t b c r
  have hq : -(Y i).2+(a*(Y j).2-h*(Y j).1)+(h*(Y k).1+(1-a)*(Y k).2)+tax v ≤ h :=
    le_trans (add_le_add (add_le_add (add_le_add (maxval _ i) (maxval _ j)) (maxval _ k)) le_rfl) l
  have u := Rat.cast_le (K:=ℝ) |>.mpr hq
  simp only [Cost23.bill,price,eqn o _ g,transQ]
  have z : (cut v o).mass=0 := rfl
  rw [z]
  push_cast at u
  unfold Y at u
  linarith only [u]
#print axioms charge
end
end Five.Lens27
