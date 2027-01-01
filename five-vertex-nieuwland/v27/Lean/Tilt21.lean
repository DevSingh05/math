import Six21
/-! A test for a general pair of moving rows. The host uses its
equatorial triangle. The crossing location and pole split drop out. -/
noncomputable section
namespace Five.Tilt21
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15 Support21
open scoped RealInnerProductSpace
set_option maxHeartbeats 3100000
set_option maxRecDepth 21000
variable {a h d e t s x y u p q v : ℝ} {c f : Space}

def first (a h : ℝ) (c f : Space) := a • f-h • c
def second (a h : ℝ) (c f : Space) := (1-a) • f+h • c

def value (c f : Space) (a h d e t : ℝ) :=
  cost !₂[1,0,0] !₂[a,h,0] !₂[d,e,t] (-f) (first a h c f) (second a h c f)

lemma balance (c f : Space) (a h : ℝ) :
    -f + first a h c f + second a h c f=0 := by
  unfold first second
  module

lemma position (a h d e T α β z : ℝ) :
    cloud !₂[1,0,0] !₂[a,h,0] !₂[d,e,T] !₂[Grid16.crossing a α β,h*β,0] z=
      Grid16.point a h d e T α β z := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [cloud,Grid16.point,family,sub_eq_add_neg]

lemma mem (a h : ℝ) {α β : ℝ} (g : Grid16.unit α) (k : Grid16.unit β) :
    (!₂[Grid16.crossing a α β,h*β,0]:Space) ∈ convexHull ℝ ({0,!₂[1,0,0],!₂[a,h,0]}:Set Space) := by
  let F : Space := !₂[1,0,0]
  let E : Space := !₂[a,h,0]
  let S : Set Space := {0,F,E}
  have z : (0:Space) ∈ S := Or.inl rfl
  have u : F∈S := Or.inr (Or.inl rfl)
  have v : E∈S := Or.inr (Or.inr rfl)
  have j := convex_convexHull ℝ S (subset_convexHull ℝ S z) (subset_convexHull ℝ S u)
    (sub_nonneg.mpr g.2) g.1 (by ring)
  have d := convex_convexHull ℝ S j (subset_convexHull ℝ S v) (sub_nonneg.mpr k.2) k.1 (by ring)
  have e : (1-β) • ((1-α) • (0:Space)+α • F)+β • E=(!₂[Grid16.crossing a α β,h*β,0]:Space) := by
    ext i;fin_cases i <;> simp [Grid16.crossing,F,E] <;> ring
  rw [e] at d;exact d

theorem trial (m : Cross a h x y u p q v) (o : Ortho2 c f) (ps : 0<s)
    (k : s*value c f a h (p-x) (q-y) (u+v) ≤ h) :
    Add18.fits (family a h x y u p q v) s c f := by
  obtain ⟨α,β,r,j,l,n,z,e⟩ := Grid16.product m
  have b := Support21.sufficient (D:=!₂[p-x,q-y,u+v]) (balance c f a h) (le_refl _)
    _ (mem a h j l) r n.le z.le
  rw [position,e] at b
  obtain ⟨L,M,N,l,j⟩ := b
  refine Panel21.pose (B:=value c f a h (p-x) (q-y) (u+v)) m o ps ⟨L,M,N,l,?_⟩ k
  intro i
  simpa only [first,second,inner_neg_left,inner_sub_left,inner_add_left,real_inner_smul_left] using j i

theorem lower (m : Cross a h x y u p q v) (o : Ortho2 c f) (ps : 0<s)
    (k : s*value c f a h (p-x) (q-y) (u+v) ≤ h) :
    s ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨g,A,B,w,h,t⟩ := trial m o ps k
  exact Five.lower (Oblique14.full m.ph m.pu) ps ⟨A,B,c,f,w,h,g,t⟩
#print axioms trial
#print axioms lower
end Five.Tilt21
