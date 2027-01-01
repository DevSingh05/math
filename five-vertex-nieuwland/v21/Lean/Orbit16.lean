import Tri16Example
/-! Two reflections suffice to use the first half of the apex interval
and the positive half of one displacement interval. The dividing
hyperplanes are included. -/
noncomputable section
namespace Five.Orbit16
open Tetra FourVertex Oblique14 Chord15
open Grid16 (centered)
set_option maxRecDepth 34000
set_option maxHeartbeats 5300000
variable {a h x y u p q v d e t : ℝ}

def low (a h x y u p q v : ℝ) := number (hull (family a h x y u p q v)) < Origin.scale

lemma reverse (m : Cross a h x y u p q v) (b : low a h x y u p q v) :
    Cross (1-a) h (1-x) y u (1-p) q v ∧ low (1-a) h (1-x) y u (1-p) q v := by
  constructor
  · refine ⟨m.ph,m.pu,m.pv,⟨by linarith only [m.pos.2],by linarith only [m.pos.1]⟩,
      m.b,by simpa using m.l,?_⟩
    have pt := add_pos m.pu m.pv
    apply meeting m.ph pt
    have j : (v*(1-x)+u*(1-p))/(u+v) = 1-(v*x+u*p)/(u+v) := by field_simp;ring
    rw [j]
    exact Oblique14.reversed (centered m)
  let Q := family a h x y u p q v
  let σ := Equiv.swap (0:Vertex) 1
  have r := Move.rebase Zone.flipX (by norm_num : (1:ℝ)≠0) (Q ∘ σ)
  rw [Meter.reindex] at r
  have eq : family (1-a) h (1-x) y u (1-p) q v =
      fun i => Zone.flipX ((1:ℝ) • (Q ∘ σ) i) := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [Q,Zone.flipX_at,family,σ,Equiv.swap_apply_def]
  unfold low;rw [eq,r];exact b

lemma swap (m : Cross a h x y u p q v) (b : low a h x y u p q v) :
    Cross a h p q v x y u ∧ low a h p q v x y u := by
  constructor
  · refine ⟨m.ph,m.pv,m.pu,m.pos,m.l,m.b,meeting m.ph (add_pos m.pv m.pu) ?_⟩
    rw [add_comm v u,add_comm (u*p),add_comm (u*q)]
    exact centered m
  let Q := family a h x y u p q v
  let σ := Equiv.swap (3:Vertex) 4
  have r := Move.rebase Zone.flipZ (by norm_num : (1:ℝ)≠0) (Q ∘ σ)
  rw [Meter.reindex] at r
  have eq : family a h p q v x y u =
      fun i => Zone.flipZ ((1:ℝ) • (Q ∘ σ) i) := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [Q,Zone.flipZ_at,family,σ,Equiv.swap_apply_def]
  unfold low;rw [eq,r];exact b

theorem representative (bad : ¬Passage5.Target) :
    ∃ a h x y u p q v, Passage15.Window a h x y u p q v ∧
      a≤1/2 ∧ x≤p ∧ low a h x y u p q v := by
  rw [Passage15.window_iff] at bad
  push Not at bad
  obtain ⟨a,h,x,y,u,p,q,v,m,b⟩ := bad
  have f := m.cross
  have low1 : low a h x y u p q v := lt_of_not_ge (fun e => b
    ((Disk13.at_least (Oblique14.full f.ph f.pu)
      (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp e))
  have sorted : ∃ a x p, Cross a h x y u p q v ∧ low a h x y u p q v ∧ a≤1/2 := by
    rcases le_total a (1/2) with w|w
    · exact ⟨a,x,p,f,low1,w⟩
    have z := reverse f low1
    exact ⟨_,_,_,z.1,z.2,by linarith only [w]⟩
  obtain ⟨a,x,p,g,l,r⟩ := sorted
  rcases le_total x p with e|e
  · exact ⟨_,_,_,_,_,_,_,_,Passage15.window_of_low g l,r,e,l⟩
  have k := swap g l
  exact ⟨_,_,_,_,_,_,_,_,Passage15.window_of_low k.1 k.2,r,e,k.2⟩

abbrev Index := Grid16.Index 256
def limit (i : Index) := (i 0).val<128 ∧ 128≤(i 2).val

theorem choose (w : Grid16.Domain a h d e t) (l : a≤1/2) (g : 0≤d) :
    ∃ i : Index, limit i ∧ (Grid16.cell i).contains a h d e t := by
  obtain ⟨i,f,H,X,Y,T⟩ := Grid16.cover (n:=256) (by decide) w
  let j : Fin 256 := if (i 0).val<128 then i 0 else 127
  let k : Fin 256 := if 128≤(i 2).val then i 2 else 128
  refine ⟨![j,i 1,k,i 3,i 4],⟨?_,?_⟩,?_,H,?_,Y,T⟩
  · change j.val<128
    unfold j;split <;> first | assumption | decide
  · change 128≤k.val
    unfold k;split <;> first | assumption | decide
  · change (Grid16.bin j 0 1).has a
    unfold j;split
    · exact f
    rename_i m
    have n : (128:ℝ)≤(i 0).val := by exact_mod_cast (not_lt.mp m)
    norm_num [Grid16.cell,Grid16.bin,Grid16.I.has] at f ⊢
    constructor <;> linarith only [f.1,n,l]
  change (Grid16.bin k (-8) 16).has d
  unfold k;split
  · exact X
  rename_i m
  have n : ((i 2).val:ℝ)≤127 := by exact_mod_cast (show (i 2).val≤127 by omega)
  norm_num [Grid16.cell,Grid16.bin,Grid16.I.has] at X ⊢
  constructor <;> linarith only [X.2,n,g]
#print axioms representative
#print axioms choose
end Five.Orbit16
