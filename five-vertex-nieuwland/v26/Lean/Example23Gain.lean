import Example23Hull
/-! The slack pays for a common enlargement by 128/127. -/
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


def extra : Opening23.Cut where
  cam := cam
  mass := 9/128
  w := cut.w
  inside := by
    intro i
    have t : cut.mass≤9/128 := by change (1:ℝ)/16≤9/128;norm_num
    exact ⟨(cut.inside i).1,(cut.inside i).2.trans t⟩
  cap := by norm_num

lemma paid {A H D E T b r : ℤ} (safe : 1221589360604 ≤ slack A H D E T b r)
    (bound : H≤98) (i j k : Vertex) :
    Cost23.bill extra i j k (A/512) (H/512) (D/512) (E/512) (T/512) 0 b r+
      Box23.loss parent extra ≤ 0 := by
  let Z := raw H D E T b r
  have m : floorCost Z i+leftCost A H Z j+rightCost A H Z k-allowance H ≤ -1221589360604 := by
    unfold slack at safe
    linarith only [below (floorCost Z) i,below (leftCost A H Z) j,below (rightCost A H Z) k,safe]
  have n : ((floorCost Z i+leftCost A H Z j+rightCost A H Z k-allowance H:ℤ):ℝ) ≤ -1221589360604 := by
    exact_mod_cast m
  have k0 := convert_price A H D E T b r i j k
  have B : (H:ℝ)≤98 := by exact_mod_cast bound
  have cmp (x y d e t α β r : ℝ) :
      Cost23.bill extra i j k x y d e t α β r =
      Cost23.bill cut i j k x y d e t α β r + y/128 := by
    have v : Cost23.target extra x y d e t α β r=Cost23.target cut x y d e t α β r := rfl
    unfold Cost23.bill
    rw [v,show extra.mass=9/128 from rfl,show cut.mass=1/16 from rfl];ring
  rw [cmp,show Box23.loss parent extra = Box23.loss parent cut from rfl]
  unfold Z at n
  dsimp only at k0
  linarith only [n,B,k0]

lemma strong_ready (j k : Fin 1) {β r : ℝ}
    (m : (portion j).edge β) (n : (portion k).edge r) :
    Box23.active extra parent 0 β r := by
  obtain ⟨b,rfl⟩ := endpoint j m
  obtain ⟨R,rfl⟩ := endpoint k n
  intro a h d e t a0 h0 d0 e0 t0 i j k
  obtain ⟨A,rfl⟩ := end_value 71 1 (x:=a) (by push_cast;exact a0)
  obtain ⟨H,rfl⟩ := end_value 97 1 (x:=h) (by push_cast;exact h0)
  obtain ⟨D,rfl⟩ := end_value 16 16 (x:=d) (by push_cast;exact d0)
  obtain ⟨E,rfl⟩ := end_value (-240) 16 (x:=e) (by push_cast;exact e0)
  obtain ⟨T,rfl⟩ := end_value 120 8 (x:=t) (by push_cast;exact t0)
  exact paid (complete A H D E T b R) (by cases H <;>decide) i j k

lemma strong_bound (loc : contains parent a h d e t) (v : unit β) (w : unit r)
    (i j k : Vertex) :
    Cost23.bill extra i j k a h d e t α β r≤0 := by
  obtain ⟨J,hj⟩ := Mesh23.cover (n:=1) (by decide) v
  obtain ⟨K,hk⟩ := Mesh23.cover (n:=1) (by decide) w
  rw [Cost23.free extra i j k a h d e t α β r rfl]
  apply Tilt21.flat (x:=(portion J).mid) (k:=(portion J).rad) hj (Cost23.up extra i j k a h d e t 0 r)
  intro z hz
  apply Tilt21.flat (x:=(portion K).mid) (k:=(portion K).rad) hk (Cost23.split extra i j k a h d e t 0 z)
  intro l hl
  exact Box23.interpolate loc (Mesh23.bounded J z hz) (strong_ready J K hz hl) i j k

/-- The base portion is reduced to 119/128, while the displacement
parameter still ranges only up to 8/128. -/
def reserve (a h : ℝ) (D : Plane) :=
  {Z : Plane | ∃ t : ℝ, 0≤t ∧ t≤cut.mass ∧
    let y := Z-t • D
    0≤y.2 ∧ a*y.2≤h*y.1 ∧ h*y.1+(1-a)*y.2≤h*(1-extra.mass)}

lemma extra_placed (loc : contains parent a h d e t) (α : ℝ) (v : unit β) (w : unit r) :
    let P := point a h d e t α β r
    ∃ z : Plane, ∀ i, Opening23.image extra.cam (P i)+z ∈ reserve a h (drift extra.cam d e t) := by
  intro P
  let D := drift extra.cam d e t
  have hp : 0<h := by linarith only [(position loc).hl]
  have g : Opening23.room a h extra.mass (Opening23.aim P extra D) := by
    unfold P D
    rw [←Cost23.link]
    exact fun i j k => sub_nonpos.mp (strong_bound loc v w i j k)
  obtain ⟨z,m⟩ := (Opening23.translation hp).mp g
  refine ⟨z,fun i => ⟨cut.w i,(cut.inside i).1,(cut.inside i).2,?_⟩⟩
  dsimp only
  rw [add_sub_right_comm]
  exact m i

def factor : ℝ := 128/127

lemma enlarge {X D : Plane} (m : X∈reserve a h D) :
    factor • X∈aperture a h (8/127) D := by
  obtain ⟨w,u,v,g⟩ := m
  have p : 0≤factor := by norm_num [factor]
  rw [show cut.mass=1/16 from rfl] at v
  rw [show extra.mass=9/128 from rfl] at g
  refine ⟨factor*w,mul_nonneg p u,by unfold factor;linarith only [v],?_⟩
  dsimp only at g ⊢
  rw [←smul_smul,←smul_sub]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,factor]
  split_ands <;> linarith only [g]

theorem enlarged (loc : contains parent a h d e t) (α : ℝ) (v : unit β) (w : unit r) :
    Witness (point a h d e t α β r) (factor*trial) := by
  let P := point a h d e t α β r
  obtain ⟨z,m⟩ := extra_placed loc α v w
  refine ⟨cam.a,cam.b,cam.c,cam.d,shot cam.a cam.b (Segment23.onPlane (factor • z))+
    (8/127:ℝ) • shot cam.a cam.b (P 3),cam.host,cam.plug,?_⟩
  intro i
  have hp : 0<h := by linarith only [(position loc).hl]
  have ok : factor • (Opening23.image cam (P i)+z) ∈ aperture a h (8/127) (drift cam d e t) :=
    enlarge (m i)
  have mul (q : Plane) : shot cam.a cam.b (Segment23.onPlane (factor • q)) =
      factor • shot cam.a cam.b (Segment23.onPlane q) := Frame23.times _ _ _ _
  change (factor*trial) • shot cam.c cam.d (P i)+_∈panel P cam.a cam.b
  rw [←smul_smul,cam.moving,←add_assoc,←mul,←Segment23.linear,←smul_add]
  unfold P point
  apply Segment23.inside cam hp
  rw [show Grid16.crossing a α β+(1-r)*d-(Grid16.crossing a α β-r*d)=d by ring,
    show h*β+(1-r)*e-(h*β-r*e)=e by ring,show r*t+(1-r)*t=t by ring]
  exact ok

theorem improved {x y u p q v : ℝ} (c : Chord15.Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    factor*trial ≤ number (hull (Oblique14.family a h x y u p q v)) := by
  apply Five.lower (Oblique14.full c.ph c.pu) (by norm_num [factor,trial])
  obtain ⟨α,β,r,i,j,l,h0,e⟩ := Grid16.product c
  rw [←e];exact enlarged loc α j ⟨l.le,h0.le⟩
#print axioms improved
end Five.Example23
