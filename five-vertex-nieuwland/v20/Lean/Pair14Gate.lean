import Pair14Turn
noncomputable section
namespace Five.Pair14
open Tetra Tetra.Expansion FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000

def body (a h p y t z u l : ℝ) : Solid :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[p,y,-u],!₂[t,z,l]]
def E : Space := !₂[1,0,0]
def V (b : ℝ) : Space := !₂[0,0,b]
def opening (a h p y t z u l b : ℝ) := panel (body a h p y t z u l) E (V b)
def Foot (a h p y : ℝ) : Prop :=
  0  ≤  y ∧ y  ≤  h ∧ a*y  ≤  h*p ∧ h*p+(1-a)*y  ≤  h

variable {a h p y t z u l : ℝ}
lemma position (pd : 0<h) (a0 : 0 ≤ a) (a1 : a ≤ 1/2) (f : Foot a h p y) :
    0 ≤ p ∧ p ≤ 1 := by
  refine ⟨le_of_mul_le_mul_left ?_ pd,le_of_mul_le_mul_left ?_ pd⟩
  · rw [mul_zero];exact (mul_nonneg a0 f.1).trans f.2.2.1
  rw [mul_one];linarith only [f.2.2.2,mul_nonneg (by linarith : 0 ≤ 1-a) f.1]

lemma clip {K : Set Plane} {i j a b : ℝ} (cv : Convex ℝ K)
    (o : ((0,0):Plane) ∈ K) (e : ((1,0):Plane) ∈ K)
    (lo : (i,-a) ∈ K) (hi : (j,b) ∈ K)
    (x : 0 ≤ i ∧ i ≤ 1) (y : 0 ≤ j ∧ j ≤ 1) (ha : 3 ≤ a) (hb : 3 ≤ b) : Gate K i j :=
  ⟨cv,o,e,Diamond9.reduce cv o e lo x (Or.inr ⟨by norm_num,by linarith⟩),
    Diamond9.reduce cv o e hi y (Or.inl ⟨by norm_num,hb⟩),x.1,x.2,y.1,y.2⟩

lemma camera (e : ℝ) (sign : e^2=1) : Ortho2 E (V e) := by
  simp only [Ortho2,E,V,Five.triple]
  split_ands <;> linarith only [sign]

lemma aperture (a h y z : ℝ) (pu : 3 ≤ u) (pl : 3 ≤ l)
    (x : 0 ≤ p ∧ p ≤ 1) (w : 0 ≤ t ∧ t ≤ 1) :
    ∃ b i j, b^2=1 ∧ Gate (opening a h p y t z u l b) i j ∧
      ((i ≤ 0.7 ∧ j ≤ 0.7) ∨ 0.7 ≤ i) := by
  have g (b : ℝ) (i : Vertex) : shot E (V b) (body a h p y t z u l i) ∈ opening a h p y t z u l b :=
    Five.corner _
  have o (b) : ((0,0):Plane) ∈ opening a h p y t z u l b := by
    have k := g b 0
    norm_num [E,V,shot,body,Five.triple] at k;exact k
  have r (b) : ((1,0):Plane) ∈ opening a h p y t z u l b := by
    have k := g b 1
    simp only [show body a h p y t z u l 1=E from rfl,E,V,shot,Five.triple] at k
    norm_num at k;exact k
  have A (b) : (p,-(b*u)) ∈ opening a h p y t z u l b := by
    simpa [body,E,V,shot,Five.triple] using g b 3
  have B (b) : (t,b*l) ∈ opening a h p y t z u l b := by
    simpa [body,E,V,shot,Five.triple] using g b 4
  have normal : Gate (opening a h p y t z u l 1) p t :=
    clip (convex_convexHull ℝ _) (o 1) (r 1) (by simpa using A 1) (by simpa using B 1) x w pu pl
  rcases le_total 0.7 p with e|e
  · exact ⟨1,p,t,by norm_num,normal,Or.inr e⟩
  rcases le_total t 0.7 with f|f
  · exact ⟨1,p,t,by norm_num,normal,Or.inl ⟨e,f⟩⟩
  exact ⟨-1,t,p,by norm_num,clip (convex_convexHull ℝ _) (o (-1)) (r (-1))
    (by simpa using B (-1)) (by simpa using A (-1)) w x pl pu,Or.inr f⟩
#print axioms aperture
end Five.Pair14
