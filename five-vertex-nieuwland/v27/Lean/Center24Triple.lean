import Center24Exclusion
/-! No choice of three projected host vertices works near the candidate.
Only the selected opening is constrained. Both frames are arbitrary. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Oblique14 Tetra.Expansion
open Center23 (projected reduced Central)
open scoped RealInnerProductSpace
set_option maxHeartbeats 10500000
set_option maxRecDepth 44000
variable {P : Solid} {A B C D : Space} {s : ℝ}
variable {a h x y u p q v : ℝ}

def opening (P : Solid) (A B : Space) (I : Finset Vertex) :=
  convexHull ℝ ((shot A B ∘ P) '' (↑I : Set Vertex))
def using_set (P : Solid) (I : Finset Vertex) (s : ℝ) :=
  ∃ A B C D : Space, Ortho2 A B ∧ Ortho2 C D ∧
    Triple22.fit (opening P A B I) (shot C D ∘ P) s

lemma enlarge {I : Finset Vertex} (fit : using_set P I s) {i j k : Vertex}
    (e : I ⊆ {i,j,k}) : projected P i j k s := by
  obtain ⟨A,B,C,D,g,f,m,z⟩ := fit
  refine ⟨A,B,C,D,g,f,m,?_⟩
  intro l
  apply convexHull_mono _ (z l)
  rintro _ ⟨w,hw,rfl⟩
  have k := e hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at k
  rcases k with rfl|rfl|rfl <;> simp

lemma extend : ∀ I : Finset Vertex, I.card≤3 →
    I ⊆ {0,1,2} ∨ I ⊆ {0,1,3} ∨ I ⊆ {0,1,4} ∨ I ⊆ {0,2,3} ∨
    I ⊆ {0,2,4} ∨ I ⊆ {1,2,3} ∨ I ⊆ {1,2,4} ∨ I ⊆ {3,4,0} ∨
    I ⊆ {3,4,1} ∨ I ⊆ {3,4,2} := by decide +kernel

lemma central (m : Near a h x y u p q v) : Central a h x y u p q v :=
  ⟨by linarith only [m.axis],by linarith only [m.low],by linarith only [m.high],m.poles⟩

theorem four (m : Near a h x y u p q v) (large : 1.007≤s) {I : Finset Vertex}
    (fit : using_set (family a h x y u p q v) I s) : 4≤I.card := by
  by_contra! bad
  have l : 0.987≤s := by linarith only [large]
  have k : 0.807≤s := by linarith only [large]
  rcases extend I (by omega) with h|h|h|h|h|h|h|h|h|h
  · exact large.not_gt (equatorial m (enlarge fit h))
  all_goals
    first
    | apply l.not_gt; exact Center23.one_pole (central m) (by decide) (by decide)
        (by decide) (by decide) (enlarge fit h)
    | apply k.not_gt; exact Center23.two_poles (central m) (by decide) (enlarge fit h)

theorem triangle (m : Near a h x y u p q v) (i j k : Vertex)
    (fit : projected (family a h x y u p q v) i j k s) : s<1.007 := by
  by_contra! t
  obtain ⟨A,B,C,D,ab,cd,f⟩ := fit
  let P := family a h x y u p q v
  have l : opening P A B {i,j,k} = reduced P A B i j k := by
    simp [opening,reduced,Set.image_insert_eq]
  have q := four m t (I:={i,j,k}) ⟨A,B,C,D,ab,cd,l.symm ▸ f⟩
  exact (show ∀ a b c : Vertex, ¬4≤({a,b,c}:Finset Vertex).card by decide +kernel) i j k q
#print axioms four
#print axioms triangle
end Five.Center24
