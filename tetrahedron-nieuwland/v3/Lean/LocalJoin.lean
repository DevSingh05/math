import LocalDefs
import Left
import FarApply
import Normalize

noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 2200000

theorem unorder {E : Edges} {a : ℝ} {σ : Equiv.Perm I}
    (claim : Attains (ordered E σ) a) : Attains E a := by
  obtain ⟨s,cert,lo,eq⟩ := claim
  refine ⟨s,reorder cert,lo,fun hi => ?_⟩
  obtain ⟨τ,v⟩ := eq hi
  exact ⟨τ.trans σ,v⟩

theorem left_branch {m : ℝ} {E : Edges} (ge : Good E)
    (d : LocalData E m) (h : M < m) : Attains E (√m) := by
  let σ : Equiv.Perm I := Equiv.swap 0 3
  have rd := ge.data
  have i : ordered E σ 0 3 = E 0 3 := rd.2 3 0
  have j : ordered E σ 0 1 = E 1 3 := rd.2 3 1
  have k : ordered E σ 0 2 = E 2 3 := rd.2 3 2
  have a : ordered E σ 1 3 = m := (rd.2 1 0).trans d.base
  have b : ordered E σ 2 3 = E 0 2 := rd.2 2 0
  have c : ordered E σ 1 2 = E 1 2 := rfl
  obtain ⟨s,f,gt⟩ := place_left (ge.perm σ) _ _ _ _ _ _ i j k a b c
    d.cmp d.v.1 d.u.2 d.w h.le (by linarith [d.range]) d.side d.other
  have inc := Real.sqrt_lt_sqrt (by linarith [M_root.lo] : 0 ≤ M) h
  have strict : target (√m) < s := by
    unfold target
    linarith only [gt,at_root M_root,mul_lt_mul_of_pos_left inc (by linarith [precise] : 0 < C)]
  exact ⟨s,reorder f,strict.le,fun le => (not_lt.mpr le strict).elim⟩

def localClaim : Prop := ∀ {m : ℝ} {E : Edges}, Good E → LocalData E m → Attains E (√m)

/-- Sort the short base and longer spokes without requiring distinct lengths.
The far cover uses B as pole. Its shortest edge is AC or CD. -/
theorem from_patch (done : localClaim) {a : ℝ} {E : Edges}
    (g : Good E) (ab : E 0 1 = 1) (pa : 0 ≤ a)
    (band : Band E a) (mn : E 0 2 = a^2 ∨ E 2 3 = a^2)
    (patch : Far.Neighborhood E) : Attains E a := by
  have rd := g.data
  obtain ⟨u,v,w,x,y,z,i,j,k⟩ := patch
  have b := band 0 2 (by decide)
  have c := band 0 3 (by decide)
  have d := band 1 2 (by decide)
  have f := band 1 3 (by decide)
  have q := band 2 3 (by decide)
  have range : 0.280725 ≤ a^2 ∧ a^2 ≤ 0.300724 := by
    constructor
    · rcases mn with t|t <;> linarith
    · rcases y with t|t|t <;> linarith
  suffices Attains E (√(a^2)) by rwa [Real.sqrt_sq pa] at this
  rcases mn with ac|cd
  · let σ : Equiv.Perm I := (Equiv.swap 1 3).trans (Equiv.swap 2 3)
    -- The desired ordering is A, C, D, B.
    have t0 : ordered E σ 0 3 = 1 := ab
    have t1 : ordered E σ 1 3 = E 1 2 := rd.2 2 1
    have t2 : ordered E σ 2 3 = E 1 3 := rd.2 3 1
    apply unorder (σ:=σ)
    apply done (g.perm σ)
    refine ⟨range,ac,?_,?_,?_,?_,?_,?_,.inl t0⟩
    · change _ ≤ E 0 3 ∧ E 0 3 ≤ _
      constructor <;> linarith
    · change _ ≤ E 2 3 ∧ E 2 3 ≤ _
      constructor <;> linarith
    · rw [t0]; norm_num
    · rw [t1]; exact ⟨u,d.2⟩
    · rw [t2]; exact ⟨v,f.2⟩
    · rw [t0,t1]; exact d.2
  · have bd : E 0 2 ≤ a^2+0.01 := by linarith
    have be : E 0 3 ≤ a^2+0.01 := by linarith
    -- With CD shortest, either end can have the larger spoke.
    rcases le_total (E 1 3) (E 1 2) with one|two
    · let σ : Equiv.Perm I := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
      have t0 : ordered E σ 0 3 = E 1 2 := rd.2 2 1
      have t1 : ordered E σ 1 3 = E 1 3 := rd.2 3 1
      have t2 : ordered E σ 2 3 = 1 := ab
      have y0 : ordered E σ 0 2 = E 0 2 := rd.2 2 0
      have y1 : ordered E σ 1 2 = E 0 3 := rd.2 3 0
      apply unorder (σ:=σ)
      apply done (g.perm σ)
      refine ⟨range,cd,?_,?_,?_,?_,?_,?_,.inr t2⟩
      · rw [y0];exact ⟨b.1,bd⟩
      · rw [y1];exact ⟨c.1,be⟩
      · rw [t0]; exact ⟨u,d.2⟩
      · rw [t1]; exact ⟨v,f.2⟩
      · rw [t2];norm_num
      · rw [t1,t0]; exact one
    · let σ : Equiv.Perm I := (Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
      have t0 : ordered E σ 0 3 = E 1 3 := rd.2 3 1
      have t1 : ordered E σ 1 3 = E 1 2 := rd.2 2 1
      have t2 : ordered E σ 2 3 = 1 := ab
      have y0 : ordered E σ 0 2 = E 0 3 := rd.2 3 0
      have y1 : ordered E σ 1 2 = E 0 2 := rd.2 2 0
      apply unorder (σ:=σ)
      apply done (g.perm σ)
      refine ⟨range,(rd.2 3 2).trans cd,?_,?_,?_,?_,?_,?_,.inr t2⟩
      · rw [y0];exact ⟨c.1,be⟩
      · rw [y1];exact ⟨b.1,bd⟩
      · rw [t0]; exact ⟨v,f.2⟩
      · rw [t1]; exact ⟨u,d.2⟩
      · rw [t2];norm_num
      · rw [t1,t0]; exact two
#print axioms from_patch
end Tetra.Spike
