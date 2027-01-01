import Grid16Reach
/-! Two wide prisms and exact stress points for the projected-edge test. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 6500000
set_option maxRecDepth 32000
variable {a h x y u p q v : ℝ}
def broad : Cell := ⟨⟨0,1⟩,⟨0,0.6⟩,⟨-4,4⟩,⟨3,4⟩,⟨0,2⟩⟩
def reverse : Cell := ⟨⟨0,1⟩,⟨0,0.6⟩,⟨-4,4⟩,⟨-4,-3⟩,⟨0,2⟩⟩

lemma both : broad.accepts ∧ reverse.accepts := by
  norm_num [Cell.accepts,Cell.low,Cell.high,Cell.area,Cell.measure,broad,reverse,
    I.blade,I.floor2,I.ceil2,I.left,I.prod,I.sub,test,trial,max_def,min_def]

theorem prisms (m : Cross a h x y u p q v) (hh : h≤0.6) (t : u+v≤2)
    (d : |p-x|≤4) (e : 3≤|q-y| ∧ |q-y|≤4) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  have px := abs_le.mp d
  have py := abs_le.mp e.2
  have ph : 0≤h ∧ h≤0.6 := ⟨m.ph.le,hh⟩
  have ht : 0≤u+v ∧ u+v≤2 := ⟨(add_pos m.pu m.pv).le,t⟩
  rcases le_total 0 (q-y) with w|w
  · have k : 3≤q-y := by simpa [abs_of_nonneg w] using e.1
    exact Cell.accepted (b:=broad) m ⟨m.pos,ph,px,⟨k,py.2⟩,ht⟩ both.1
  have k : q-y≤ -3 := by
    have j := e.1
    rw [abs_of_nonpos w] at j
    linarith
  exact Cell.accepted (b:=reverse) m ⟨m.pos,ph,px,⟨py.1,k⟩,ht⟩ both.2

namespace Example

def P := family 0.5 0.3 (-0.625) 0.35 0.25 1.625 (-0.15) 0.25

theorem gain :
    1.24 ≤ number (hull P) ∧
    ¬test (0.5^2+(-0.5)^2) (0.3*0.5) (length2 2.25 (-0.5) 0.5) ∧
    chord (-0.625) 0.35 0.25 1.625 (-0.15) 0.25/(1+0.5/0.3)<1 := by
  have g : Cross 0.5 0.3 (-0.625) 0.35 0.25 1.625 (-0.15) 0.25 := by
    constructor
    all_goals first | solve | norm_num
                    | apply Chord15.meeting <;> norm_num [Oblique14.reach]
  let D := dist (P 4) (P 3)
  have pd : 0<D := by unfold D P;rw [length_eq];exact chord_pos g
  obtain ⟨n,un,ax⟩ := axis pd
  change P 4-P 3=D • n at ax
  have f : Meter.Full P := full g.ph g.pu
  obtain ⟨c,w,i,j,L,Z,b⟩ := chart f g.meet un ax
  have es : D^2=5.5625 := by unfold D P;rw [length_eq,sq];norm_num [length2]
  have dl : 2.35 ≤D := by nlinarith only [es,pd]
  have t : 0.940625 ≤ D^2*L^2 := by
    have z := metric b ax
    norm_num [m2,edge,max_def] at z
    linarith only [z]
  have bound := size_one g i b.first j b.last
  refine ⟨?_,by norm_num [test,trial,length2],?_⟩
  · apply Five.lower f (by norm_num) (projected b g.meet ax pd (by norm_num) ?_)
    rw [show volume P = 0.3*(0.25+0.25) from determinant g]
    change dist (P j) (P i) ≤ 1 at bound
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pd)
    linarith only [t,es,mul_le_mul_of_nonneg_right dl (mul_nonneg (sq_nonneg D) (sq_nonneg L)),
      mul_le_mul_of_nonneg_right bound (mul_nonneg (sq_nonneg D) (sq_nonneg L))]
  rw [div_lt_one (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [sq]
  norm_num [length2]

theorem limit :
    ¬test (m2 0.5 0.866 0 0 6) (0.866*6) (length2 0 0 6) ∧
    1.01 ≤ number (hull (family 0.5 0.866 0.5 0.2 3 0.5 0.2 3)) := by
  have e : Pair14.Foot 0.5 0.866 0.5 0.2 := by norm_num [Pair14.Foot]
  refine ⟨by norm_num [test,trial,m2,edge,max_def,length2],?_⟩
  exact (Pair14.two_tall (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    e e (by norm_num) (by norm_num)).2.1
#print axioms gain
#print axioms limit
end Example
#print axioms prisms
end Five.Grid16
