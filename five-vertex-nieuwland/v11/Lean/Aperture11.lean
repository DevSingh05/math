import FrontierAttempt

/-! Pull each of the three support directions back to space before
taking its range. The translation is recovered for each realization. -/
namespace Five.Aperture11
open Tetra FourVertex Tetra.Expansion Box7 Box7.Pack Atlas Cells
open scoped RealInnerProductSpace
set_option maxRecDepth 35000
set_option maxHeartbeats 4200000
abbrev Row := Fin 3 → ℚ
structure Frame where
  u : Row
  v : Row
def sup (B : Box) (w : Row) := Lift10.sup3 B (w 0) (w 1) (w 2)
def mix (f : Frame) (p q : ℚ) : Row := fun i => p*f.u i+q*f.v i
def bill (B : Box) (f : Frame) (a h : ℚ) :=
  R*(sup B (mix f (-h) a)+sup B (mix f h (1-a))+sup B (mix f 0 (-1))) ≤ h

def ok (B : Box) (f : Frame) : Prop :=
  orthoQ f.u f.v ∧ 0 < B.lo 1 ∧
  bill B f ((B.lo 0:ℚ)/N) ((B.lo 1:ℚ)/N) ∧
  bill B f ((B.lo 0:ℚ)/N) ((B.hi 1:ℚ)/N) ∧
  bill B f ((B.hi 0:ℚ)/N) ((B.lo 1:ℚ)/N) ∧
  bill B f ((B.hi 0:ℚ)/N) ((B.hi 1:ℚ)/N)
instance (B f a h) : Decidable (bill B f a h) := by unfold bill;infer_instance
instance (B f) : Decidable (ok B f) := by unfold ok;infer_instance
noncomputable section
variable {B : Box} {f : Frame} {x : Cells.E}

def val (w : Row) (x : Cells.E) (i : Vertex) := ⟪embed w,geom x i⟫

lemma support (m : Cam.region B x) (f : Frame) (p q : ℚ) (i : Vertex) :
    (p:ℝ)*val f.u x i + q*val f.v x i ≤ sup B (mix f p q) := by
  have k := Lift10.support3 (Cam.near_mem m) (mix f p q 0) (mix f p q 1) (mix f p q 2) i
  apply le_trans _ k
  apply le_of_eq
  simp [val,Shadow9.dot,mix,embed]
  ring

lemma cost (m : Cam.region B x) {a h : ℚ} (k : bill B f a h) :
    EndView.clears (a:ℝ) h R (val f.u x) (val f.v x) := by
  intro i j l
  have u := support m f (-h) a i
  have v := support m f h (1-a) j
  have w := support m f 0 (-1) l
  have c := (Rat.cast_le (K:=ℝ)).mpr k
  push_cast at u v w c
  unfold EndView.fee
  apply le_trans _ c
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ R by norm_num [R])
  linarith only [u,v,w]

lemma between {a b y p q r : ℝ} (m : a ≤ y ∧ y ≤ b)
    (l : p*a+q ≤ r) (h : p*b+q ≤ r) : p*y+q ≤ r := by
  rcases le_total p 0 with k|k
  · linarith only [mul_le_mul_of_nonpos_left m.1 k,l]
  linarith only [mul_le_mul_of_nonneg_left m.2 k,h]

lemma room {a b g h z t r : ℝ} {X Y : Vertex → ℝ}
    (m : a ≤ z ∧ z ≤ b) (n : g ≤ t ∧ t ≤ h)
    (ll : EndView.clears a g r X Y) (lh : EndView.clears a h r X Y)
    (hl : EndView.clears b g r X Y) (hh : EndView.clears b h r X Y) :
    EndView.clears z t r X Y := by
  intro i j k
  have line {w : ℝ} (l : EndView.clears w g r X Y) (u : EndView.clears w h r X Y) :
      r*EndView.fee w t X Y i j k ≤ t := by
    have L := l i j k
    have U := u i j k
    unfold EndView.fee at L U ⊢
    have e := between (p:=r*(X j-X i)-1) (q:=r*(w*Y i+(1-w)*Y j-Y k)) (r:=0) n
      (by linarith only [L]) (by linarith only [U])
    linarith only [e]
  have L := line ll lh
  have U := line hl hh
  unfold EndView.fee at L U ⊢
  have e := between (p:=r*(Y i-Y j)) (q:=r*(t*(X j-X i)+Y j-Y k)) (r:=t) m
    (by linarith only [L]) (by linarith only [U])
  linarith only [e]

theorem fit (m : Cam.region B x) (k : ok B f) : Witness (geom x) (R:ℝ) := by
  obtain ⟨o,l,a,b,c,d⟩ := k
  have bounds (i : Fin 8) :
      (((B.lo i:ℚ)/N:ℚ):ℝ) ≤ x i ∧ x i ≤ (((B.hi i:ℚ)/N:ℚ):ℝ) := by
    norm_num [N]
    constructor <;> linarith only [m i]
  have ph : 0 < x 1 := lt_of_lt_of_le
    (Rat.cast_pos.mpr (div_pos (by exact_mod_cast l) (by norm_num [N]))) (bounds 1).1
  let A : Space := !₂[1,0,0]
  let D : Space := !₂[0,1,0]
  have proj (i : Vertex) : (ix x 0 i,ix x 1 i) ∈ panel (geom x) A D := by
    have g : shot A D (geom x i) = (ix x 0 i,ix x 1 i) := by
      rw [geom_eq];norm_num [shot,A,D,Flat.geom,Five.triple]
    rw [←g];exact Five.corner i
  exact EndView.apply_shift (A:=A) (B:=D) (by simp only [A,D,Ortho2,Five.triple];norm_num)
    ((orthoQ_iff _ _).mp o) (proj 0) (proj 1) (proj 2) ph (fun _ => rfl)
    (room (bounds 0) (bounds 1) (cost m a) (cost m b) (cost m c) (cost m d))

#print axioms fit
end
end Five.Aperture11
