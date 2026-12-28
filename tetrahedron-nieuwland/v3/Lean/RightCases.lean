import RightGeometry

/-! Realizing the three ordered triples in the right-hand local calculation.
The edge array E is written with a shortest base edge 01 and apex 3. -/
noncomputable section
namespace SharpRight
open Real Tetra
set_option maxHeartbeats 1200000

private def cycle120 : Equiv.Perm I := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
private def cycle201 : Equiv.Perm I := (Equiv.swap 0 2).trans (Equiv.swap 0 1)

/-- Case A. The longest spoke is incident with the chosen shortest edge. -/
theorem fitsA {E : Edges} {m b c d e s : ℝ} {strict : Prop} (ge : Tetra.Good E)
    (u : E 0 3 = 1) (v : E 1 3 = 1-b) (w : E 2 3 = 1-c)
    (h : E 0 1 = m) (k : E 0 2 = m+d) (n : E 1 2 = m+e)
    (ok : Good s ⟨1-b,1-c,1,m+e,m,m+d,1-c,m+d⟩ strict) :
    ∃ S : ℝ, Fits E S ∧ s ≤ S ∧ (strict → s < S) := by
  apply fits ge cycle120 (Equiv.swap 1 2) u
  change Good s ⟨E 1 3,E 2 3,E 0 3,E 1 2,E 1 0,E 2 0,E 2 3,E 0 2⟩ strict
  rw [ge.data.2 1 0,ge.data.2 2 0,u,v,w,h,k,n]
  exact ok

/-- Cases B and C. The longest spoke is opposite the chosen shortest edge.
It is enough for one of the two algebraic tests to succeed. -/
theorem fitsBC {E : Edges} {m b c d e s : ℝ} {strict : Prop} (ge : Tetra.Good E)
    (u : E 0 3 = 1-b) (v : E 1 3 = 1-c) (w : E 2 3 = 1)
    (h : E 0 1 = m) (k : E 0 2 = m+d) (n : E 1 2 = m+e)
    (ok : Good s ⟨1-c,1,1-b,m+e,m,m+d,1-b,m+d⟩ strict ∨
          Good s ⟨1-b,1,1-c,m+d,m,m+e,1-c,m+e⟩ strict) :
    ∃ S : ℝ, Fits E S ∧ s ≤ S ∧ (strict → s < S) := by
  rcases ok with good | good
  · apply fits ge cycle120 cycle201 w
    change Good s ⟨E 1 3,E 2 3,E 0 3,E 1 2,E 1 0,E 2 0,E 0 3,E 2 0⟩ strict
    rw [ge.data.2 1 0,ge.data.2 2 0,u,v,w,h,k,n]
    exact good
  · apply fits ge (Equiv.swap 1 2) (Equiv.swap 0 2) w
    change Good s ⟨E 0 3,E 2 3,E 1 3,E 0 2,E 0 1,E 2 1,E 1 3,E 2 1⟩ strict
    rw [ge.data.2 2 1,u,v,w,h,k,n]
    exact good

#print axioms fitsA
#print axioms fitsBC
end SharpRight
