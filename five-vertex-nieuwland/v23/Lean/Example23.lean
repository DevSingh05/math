import Example23Gain
/-! A single explicit moving frame and a single explicit host frame
on the entire representative. Only translation varies. -/
noncomputable section
namespace Five.Example23
open Tetra FourVertex Real
open Bulk20 (contains)
open Segment23 (aperture drift)
open Mesh23 (portion)
open Grid16 (trial point unit)
set_option maxHeartbeats 5900000
set_option maxRecDepth 36000
variable {a h d e t α β r : ℝ}

lemma uniform_bound (loc : contains parent a h d e t) (v : unit β) (w : unit r)
    (i j k : Vertex) :
    Cost23.bill cut i j k a h d e t α β r≤0 := by
  obtain ⟨J,hj⟩ := Mesh23.cover (n:=1) (by decide) v
  obtain ⟨K,hk⟩ := Mesh23.cover (n:=1) (by decide) w
  rw [Cost23.free cut i j k a h d e t α β r rfl]
  apply Tilt21.flat (x:=(portion J).mid) (k:=(portion J).rad) hj (Cost23.up cut i j k a h d e t 0 r)
  intro z hz
  apply Tilt21.flat (x:=(portion K).mid) (k:=(portion K).rad) hk (Cost23.split cut i j k a h d e t 0 z)
  intro l hl
  exact Box23.interpolate loc (Mesh23.bounded J z hz) (ready J K hz hl) i j k

theorem placed (loc : contains parent a h d e t) (α : ℝ) (v : unit β) (w : unit r) :
    let P := point a h d e t α β r
    ∃ z : Plane, ∀ i, Opening23.image cut.cam (P i)+z ∈ aperture a h cut.mass (drift cut.cam d e t) := by
  intro P
  let D := drift cut.cam d e t
  have hp : 0<h := by linarith only [(position loc).hl]
  have g : Opening23.room a h cut.mass (Opening23.aim P cut D) := by
    unfold P D
    rw [←Cost23.link]
    exact fun i j k => sub_nonpos.mp (uniform_bound loc v w i j k)
  obtain ⟨z,m⟩ := (Opening23.translation hp).mp g
  refine ⟨z,fun i => ⟨cut.w i,(cut.inside i).1,(cut.inside i).2,?_⟩⟩
  dsimp only
  rw [add_sub_right_comm]
  exact m i

theorem same_frames (loc : contains parent a h d e t) (α : ℝ) (v : unit β) (w : unit r) :
    let P := point a h d e t α β r
    ∃ z : Plane, ∀ i, trial • shot cam.c cam.d (P i)+z ∈ panel P cam.a cam.b := by
  intro P
  have hp : 0<h := by linarith only [(position loc).hl]
  have g : Opening23.room a h cut.mass (Opening23.aim P cut (drift cut.cam d e t)) := by
    unfold P
    rw [←Cost23.link]
    exact fun i j k => sub_nonpos.mp (uniform_bound loc v w i j k)
  unfold P point
  apply Opening23.fit (k:=cut) hp
  rw [show Grid16.crossing a α β+(1-r)*d-(Grid16.crossing a α β-r*d)=d by ring,
    show h*β+(1-r)*e-(h*β-r*e)=e by ring,show r*t+(1-r)*t=t by ring]
  exact g

#print axioms improved
#print axioms same_frames
#print axioms placed
#print axioms strip
#print axioms pentagon
#print axioms certified
end Five.Example23
