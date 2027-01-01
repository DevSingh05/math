import Tilt18Bill
/-! A full five-parameter test allowing separate host and moving edges.
Every crossing point and division of the total height is included. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Real Chord15 Oblique14
open Grid16 (Cell trial length2 tpos)
open scoped RealInnerProductSpace
set_option maxHeartbeats 6500000
set_option maxRecDepth 39000

def wins (b : Cell) := ∃ (i j : Fin 3) (c : ℝ),
  pass (bound b i) (bound b j) ⟨b.low,b.high⟩ b c ∨
  pass (bound b i) (bound b j) (bound b j).len b c

variable {a h x y u p q v : ℝ} {b : Cell}
theorem uniform (m : Cross a h x y u p q v)
    (k : b.contains a h (p-x) (q-y) (u+v)) (ok : wins b) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨i,j,c,r⟩ := ok
  let d := p-x
  let e := q-y
  let t := u+v
  let P := family a h x y u p q v
  let D := chord x y u p q v
  let J := data a h d e t j
  let F := data a h d e t i
  have pd : 0<D := chord_pos m
  have pt : 0<t := add_pos m.pu m.pv
  have z : length2 d e t = D^2 := (Grid16.sq x y u p q v).symm
  have s := Cell.interval k
  have f : Contains (bound b i) F := enclosed k i
  have g : Contains (bound b j) J := enclosed k j
  have w : h*t ≤ b.area :=
    mul_le_mul k.2.1.2 k.2.2.2.2.2 pt.le (m.ph.le.trans k.2.1.2)
  obtain ⟨mo,C⟩ := moving m i
  have full : Meter.Full P := Oblique14.full m.ph m.pu
  have ed : Tri16.size (pole d e t)=D^2 := (sq d e t).trans z
  have fit {T : ℝ} {W : Span} (host : Opening P T J.M J.g)
      (num : W.has T) (good : pass (bound b i) (bound b j) W b c) :
      Witness P trial := by
    have l := good.2.2.1.trans_le num.1
    have n := good.2.1.trans_le g.m.1
    have a := good.1.trans_le f.m.1
    let H := √J.M
    let L := √T
    let R := √F.M
    have hp : 0<H := sqrt_pos.mpr n
    have lp : 0<L := sqrt_pos.mpr l
    have rp : 0<R := sqrt_pos.mpr a
    have hl : T=L^2 := (sq_sqrt l.le).symm
    have hm : J.M=H^2 := (sq_sqrt n.le).symm
    have hr : F.M=R^2 := (sq_sqrt a.le).symm
    obtain ⟨sg,st,cost⟩ := adequate f C g.g (hl ▸ num : W.has (L^2)) pd hp rp lp
      (mul_pos m.ph pt) w (g.m.1.trans_eq hm) hr z s good
    rw [hl,hm] at host
    have u0 : Moving P (pole d e t) F.M F.B (h*t) := mo
    rw [hr] at u0
    exact exact_fit m.meet (pole_eq _ _ _ _ _ _ _ _) pd rp lp hp tpos ed host u0 st cost
  have op := opening (a:=a) (h:=h) (x:=x) (y:=y) (u:=u) (p:=p) (q:=q) (v:=v) j
  apply Five.lower full tpos
  rcases r with r|r
  · exact fit (W:=⟨b.low,b.high⟩) op.1 s r
  exact fit op.2 g.l r

theorem disk (m : Cross a h x y u p q v)
    (k : b.contains a h (p-x) (q-y) (u+v)) (ok : wins b) :
    Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full m.ph m.pu)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
      (Grid16.beats.le.trans (uniform m k ok))
#print axioms uniform
#print axioms disk
end Five.Tilt18
