import Face18Ratios
/-! Uniform triangular placements for all pole crossings and all splits
of a given height. The orientation is chosen from the interval prices. -/
noncomputable section
namespace Five.Face18
open Tetra FourVertex Real Chord15 Oblique14
open Tilt18 (data Span Data bound)
open Grid16 (Cell length2 trial tpos)
set_option maxHeartbeats 6500000
set_option maxRecDepth 37000

def limit (c : Cell) (i j : Fin 3) :=
  √((bound c j).len.lo * lower c i)/trial

structure Ticket (c : Cell) (i j : Fin 3) (u v : ℝ) : Prop where
  pos : 0<c.low
  scale : rates c u v
  host : 0 < (bound c j).len.lo
  plug : 0 < lower c i
  wide : trial^2*upper c i ≤ (bound c j).len.lo
  tall : trial^2*(bound c j).len.hi*c.T.ceil2 ≤
    (bound c i).len.lo*c.T.ceil2+(detI c i).floor2
  charges :
    let x := high (leftI c j).hi u v
    let y := high (rightI c j).hi u v
    max (first c i) (second c i) + min x y ≤ limit c i j ∧
    min (first c i) (second c i) + max x y ≤ limit c i j

def wins (c : Cell) := ∃ i j u v, Ticket c i j u v

variable {a h d e t x y u p q v f g : ℝ} {c : Cell} {i j : Fin 3}

theorem sound (b : c.contains a h d e t) (pt : 0<t) (k : Ticket c i j f g) :
    accepts a h d e t trial i j := by
  let z := data a h d e t i
  let L := (data a h d e t j).len
  let A := left a h j
  let R := right a h j
  let S := length2 d e t
  have t0 := tpos
  have ps : 0<S := by unfold S length2;positivity
  have eq : (√S)^2=S := sq_sqrt ps.le
  have m := Tilt18.enclosed b i
  have l : (bound c j).len.has L := (Tilt18.enclosed b j).l
  have ap : (leftI c j).has A := (intervals b j).1
  have rp : (rightI c j).has R := (intervals b j).2.1
  obtain ⟨p0,p1,b0,b1⟩ := metric b k.pos i
  have pl : 0<L := k.host.trans_le l.1
  have pz : 0<z.M/S := k.plug.trans_le p0
  have pm : 0<z.M := (div_pos_iff_of_pos_right ps).mp pz
  have w : trial^2*(z.M/S)≤L := (mul_le_mul_of_nonneg_left p1 (sq_nonneg _)).trans (k.wide.trans l.1)
  have zt : trial^2*L*t^2≤z.M := by
    change _ ≤ (data a h d e t i).M
    rw [(identities a h d e t i).2.1]
    have tn := (Grid16.I.powers b.2.2.2.2).2
    exact vertical m.l.1 ((sq_pos_of_pos pt).trans_le tn) tn (sq_nonneg _) k.tall l.2
      (Grid16.I.powers (intervals b i).2.2.1).1
  have ac : L-A=R := (triangle (a:=a) (h:=h) (x:=0) (y:=0) (u:=0) (p:=0) (q:=0)
    (v:=0) (d:=d) (e:=e) (t:=t) j).2
  have bc : z.M-z.B=z.C := by
    unfold z;fin_cases i <;> simp [data] <;> ring
  have top : trial*limit c i j ≤ √(L*(z.M/S)) := by
    rw [limit,mul_div_cancel₀ _ t0.ne']
    exact Real.sqrt_le_sqrt (mul_le_mul l.1 p0 k.plug.le pl.le)
  have step {X Y P Q : ℝ} (c1 : X≤P) (c2 : Y≤Q) (c3 : P+Q≤limit c i j) :
      trial*(X+Y)≤√(L*(z.M/S)) :=
    (mul_le_mul_of_nonneg_left ((add_le_add c1 c2).trans c3) t0.le).trans top
  have t1 := scale b pt k.scale
  have t2 : 0≤t/√S := by positivity
  have g1 := estimate t2 t1 ap.2
  have g2 := estimate t2 t1 rp.2
  refine ⟨pl,pm,?_⟩
  change Pay L A z.M z.B t (√S) trial ∨ Pay L R z.M z.B t (√S) trial
  unfold Pay
  rw [eq,ac,show L-R=A by linarith only [ac],bc]
  rcases pairing k.charges with r|r
  · exact Or.inl ⟨w,zt,step b0 g2 r.1,step b1 g1 r.2⟩
  exact Or.inr ⟨w,zt,step b0 g1 r.1,step b1 g2 r.2⟩

theorem uniform (m : Cross a h x y u p q v) (b : c.contains a h (p-x) (q-y) (u+v))
    (w : wins c) : trial ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨i,j,f,g,k⟩ := w
  exact score m tpos (sound b (add_pos m.pu m.pv) k)
#print axioms sound
#print axioms uniform
end Five.Face18
