import Blend

/-! Integer certificate for a direction varying continuously along
a grid coordinate. The two end directions need not be equal. -/
namespace Five.Rotor
open Box7 Box7.Pack Cells Atlas Spin8
set_option maxHeartbeats 3700000
set_option maxRecDepth 20000

structure Law where
  axis : Axis
  v : Rot
  m : ℤ
  start : ℤ
  stop : ℤ

def Law.first (c : Law) := adjust c.v c.m c.start
def Law.last (c : Law) := adjust c.v c.m c.stop

def ok (B : Box) (c : Law) : Prop :=
  let a := c.axis
  let l := B.lo a
  let u := B.hi a
  0 < B.lo 1 ∧ a ≠ 1 ∧ l < u ∧ base c.v ∧ 0 < c.m ∧
    corners B a l l c.first c.first ∧ corners B a u u c.last c.last ∧
    corners B a u l c.first c.last

instance (B c) : Decidable (ok B c) := by unfold ok;dsimp only;infer_instance

def direction (B : Box) (c : Law) (q : Node) : Rot :=
  blend (B.hi c.axis-q c.axis) (q c.axis-B.lo c.axis) c.first c.last

lemma corners_form {B : Box} {q : Node} {a : Axis} {l u : ℤ} {v w : Rot}
    (h : InBox q B) (p : 1 ≠ a) (ok : corners B a l u v w) (i j k : Vertex) :
    F v (pin a l q) i j k + F w (pin a u q) i j k ≤ 0 := by
  have g := slices h ok i j k
  have r (t) : pin a t (fun _ => q 0) 0 = pin a t q 0 := by simp [pin]
  have H (t) : pin a t q 1 = q 1 := by simp [pin,p]
  unfold both at g
  unfold F
  simpa only [r,H] using g

theorem sound_at {B : Box} {q : Node} {c : Law} (b : InBox q B) (a : ok B c) :
    good (direction B c q) ∧ ∀ i j k, F (direction B c q) q i j k ≤ 0 := by
  obtain ⟨_,neq,lt,valid,m,left,right,both⟩ := a
  let L := B.hi c.axis-q c.axis
  let K := q c.axis-B.lo c.axis
  have l : 0 ≤ L := sub_nonneg.mpr (b c.axis).2
  have k : 0 ≤ K := sub_nonneg.mpr (b c.axis).1
  have z : 0 < L+K := by unfold L K;linarith only [lt]
  have g : (L+K)*q c.axis = L*B.lo c.axis + K*B.hi c.axis := by unfold L K;ring
  refine ⟨mixed valid m z _ _,?_⟩
  intro i j t
  have u := corners_form b neq.symm left i j t
  have v := corners_form b neq.symm right i j t
  have w := corners_form b neq.symm both i j t
  apply nonpos_of_mul_nonpos_right _ z
  change (L+K)*F (blend L K c.first c.last) q i j t ≤ 0
  rw [bernstein neq.symm g i j t c.first c.last rfl]
  exact add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [u]))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [v])))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg l k) w)

theorem fit {B : Box} {q : Node} {c : Law} (h : InBox q B) (k : ok B c) :
    Witness (geom (grid N q)) (R:ℝ) :=
  grid_fit (k.1.trans_le (h 1).1) (sound_at h k).1 (sound_at h k).2

theorem safe_cell {B : Box} {q : Node} {c : Law} {x : Cells.E} (h : InBox q B)
    (k : ok B c) (f : Atlas.Core x) (d : Atlas.close x q) :
    Origin.scale < FourVertex.number (hull (geom x)) :=
  Atlas.discard f d (fit h k)
#print axioms sound_at
#print axioms fit
#print axioms safe_cell
end Five.Rotor
