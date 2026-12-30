import Face18Metric
/-! Control the two signed offsets and the projected length on a
closed cell, retaining both equivalent formulae from the metric. -/
noncomputable section
namespace Five.Face18
open Real
open Tilt18 (data Span Data bound)
open Grid16 (Cell length2)
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000

variable {a h d e t x y z k w u v l r : ℝ} {c : Cell} {i : Fin 3}

def down (c : Cell) (x : ℝ) := if x<0 then x/c.low else x/c.high
def up (c : Cell) (x : ℝ) := if x<0 then x/c.high else x/c.low

lemma below (p : 0<c.low) (h : c.low≤z ∧ z≤c.high) (g : x≤y) :
    down c x ≤ y/z := by
  have vz := p.trans_le h.1
  apply le_trans _ (div_le_div_of_nonneg_right g vz.le)
  unfold down
  split
  · rw [div_le_div_iff₀ p vz]
    exact mul_le_mul_of_nonpos_left h.1 (by linarith)
  exact div_le_div_of_nonneg_left (by linarith) vz h.2

lemma above (p : 0<c.low) (h : c.low≤z ∧ z≤c.high) (g : x≤y) :
    x/z ≤ up c y := by
  have vz := p.trans_le h.1
  apply (div_le_div_of_nonneg_right g vz.le).trans
  unfold up
  split
  · rw [div_le_div_iff₀ vz (vz.trans_le h.2)]
    exact mul_le_mul_of_nonpos_left h.2 (by linarith)
  exact div_le_div_of_nonneg_left (by linarith) p h.1

lemma offset (p : 0<c.low) (h : c.low≤z ∧ z≤c.high)
    (eq : x=y*z-t) (ux : x≤w) (uy : y≤u) (lt : l≤t) :
    x/z ≤ min (u-down c l) (up c w) := by
  have f : x/z=y-t/z := by rw [eq,sub_div,mul_div_cancel_right₀ _ (p.trans_le h.1).ne']
  exact le_min (f.trans_le (sub_le_sub uy (below p h lt))) (above p h ux)

def lower (c : Cell) (i : Fin 3) :=
  let b := bound c i
  max (b.len.lo-b.g.ceil2/c.low) (b.M.lo/c.high)

def upper (c : Cell) (i : Fin 3) :=
  let b := bound c i
  min (b.len.hi-b.g.floor2/c.high) (b.M.hi/c.low)

def first (c : Cell) (i : Fin 3) :=
  let b := bound c i
  min ((leftI c i).hi-down c (b.g.prod (dotLI c i)).lo) (up c b.B.hi)

def second (c : Cell) (i : Fin 3) :=
  let b := bound c i
  min ((rightI c i).hi-down c (b.g.prod (dotRI c i)).lo) (up c b.C.hi)

theorem metric (f : c.contains a h d e t) (p : 0<c.low) (i : Fin 3) :
    let z := data a h d e t i
    let S := length2 d e t
    lower c i ≤ z.M/S ∧ z.M/S ≤ upper c i ∧
      z.B/S ≤ first c i ∧ z.C/S ≤ second c i := by
  have k := c.interval f
  have ps := p.trans_le k.1
  obtain ⟨j,g,m,b,r⟩ := Tilt18.enclosed f i
  obtain ⟨A,C,_,X,Y⟩ := intervals f i
  obtain ⟨e1,e2,e3,e4⟩ := identities a h d e t i
  have z := Grid16.I.powers g
  have ml : 0≤(bound c i).M.lo := by
    have pd (j : Span) : 0≤((Tilt18.add (Tilt18.power j) (Tilt18.power c.H)).prod (Tilt18.power c.T)).lo := by
      unfold Grid16.I.prod
      repeat' apply le_min
      all_goals simp only [Tilt18.add,Tilt18.power,Grid16.I.floor2,Grid16.I.ceil2];positivity
    fin_cases i
    · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact add_nonneg (pd c.A) (sq_nonneg _)
    exact add_nonneg (pd c.A.left) (sq_nonneg _)
  have mh := ml.trans (m.1.trans m.2)
  have q : (data a h d e t i).M/length2 d e t =
      (data a h d e t i).len-(data a h d e t i).g^2/length2 d e t := by
    rw [e1,sub_div,mul_div_cancel_right₀ _ ps.ne']
  refine ⟨max_le ?_ ?_,le_min ?_ ?_,offset p k e3 b.2 A.2 (Grid16.I.times g X).1,
    offset p k e4 r.2 C.2 (Grid16.I.times g Y).1⟩
  · rw [q]
    exact sub_le_sub j.1 ((div_le_div_of_nonneg_right z.2 ps.le).trans
      (div_le_div_of_nonneg_left ((sq_nonneg _).trans z.2) p k.1))
  · exact (div_le_div_of_nonneg_left ml ps k.2).trans (div_le_div_of_nonneg_right m.1 ps.le)
  · rw [q]
    have pp : 0≤(bound c i).g.floor2 := sq_nonneg _
    exact sub_le_sub j.2 ((div_le_div_of_nonneg_left pp ps k.2).trans
      (div_le_div_of_nonneg_right z.1 ps.le))
  exact (div_le_div_of_nonneg_right m.2 ps.le).trans (div_le_div_of_nonneg_left mh p k.1)
#print axioms metric
end Five.Face18
