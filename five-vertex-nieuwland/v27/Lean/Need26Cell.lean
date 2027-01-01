import Need26
/-! Both endpoints and every intermediate crossing on each arm
give actual solids with five extreme vertices in one closed cell. -/
noncomputable section
namespace Five.Need26
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 6400000
set_option maxRecDepth 35000
variable {h r ε : ℝ} {Z : Plane}

def inside (h : ℝ) (Z : Plane) :=
  0<Z.2 ∧ Z.2<h ∧ Z.2/2<h*Z.1 ∧ h*Z.1+Z.2/2<h

lemma inner (p : 0<h) (e : 0<ε) (u : ε≤1) (i : Fin 3) : inside h (J h ε i) := by
  have f := mul_pos e p
  have k := mul_le_mul_of_nonneg_right u p.le
  fin_cases i <;> norm_num [inside,J,middle,equator] <;> split_ands <;> linarith only [f,k,p]

lemma real_cross (k : h^2≤3/4) (g : inside h Z) (l : 0<r) (u : r<1) :
    Chord15.Cross (1/2) h Z.1 Z.2 (r*h) Z.1 Z.2 ((1-r)*h) := by
  have p := g.1.trans g.2.1
  have t : r*h+(1-r)*h=h := by ring
  have eq (v : ℝ) : ((1-r)*h*v+r*h*v)/(r*h+(1-r)*h)=v := by
    rw [t];field_simp;ring
  refine ⟨p,mul_pos l p,mul_pos (sub_pos.mpr u) p,by norm_num,by linarith,by linarith,?_⟩
  apply Chord15.meeting p (t.symm ▸ p)
  rw [eq,eq]
  unfold reach
  unfold inside at g
  split_ands <;> linarith only [g]

theorem extreme (g : inside h Z) (l : 0<r) (u : r<1) :
    Passage5.Extreme (point h Z r) := by
  have p := g.1.trans g.2.1
  have left : 0 < Z.1 := pos_of_mul_pos_right (by linarith only [g.1,g.2.2.1] : 0<h*Z.1) p.le
  have right : Z.1 < 1 := (mul_lt_mul_iff_right₀ p).mp (by linarith only [g.1,g.2.2.2])
  have low := mul_pos l p
  have high := mul_pos (sub_pos.mpr u) p
  let N : Vertex → Space := ![!₂[-1,0,0],!₂[1,0,0],!₂[0,1,0],!₂[0,0,-1],!₂[0,0,1]]
  let P := point h Z r
  have sep (i j : Vertex) (n : j≠i) : ⟪N i,P j⟫ < ⟪N i,P i⟫ := by
    rw [Shadow9.dot,Shadow9.dot]
    fin_cases i <;>fin_cases j <;>
      first | exact False.elim (n rfl) | norm_num [N,P,point,family]
    all_goals linarith only [p,low,high,left,right,g.2.1]
  intro i mem
  let f := innerₗ Space (N i)
  have cut : convexHull ℝ (Set.range (P ∘ i.succAbove)) ⊆ {x | f x < f (P i)} := by
    apply convexHull_min _ (convex_halfSpace_lt f.isLinear _)
    rintro _ ⟨j,rfl⟩
    exact sep i _ (Fin.succAbove_ne i j)
  exact (lt_irrefl (f (P i))) (cut mem)

/-- Indices (127,221,0,128,27) with the offset included in the fourth byte. -/
def cell : Bulk20.Box := ⟨255/512,443/512,16/512,16/512,440/512,1/512,16/512,8/512⟩

def sample (P : Solid) :=
  Meter.Full P ∧ Passage5.Extreme P ∧ ∃ Z r, inside (433/500) Z ∧ 0<r ∧ r<1 ∧
  P=point (433/500) Z r ∧
  Chord15.Cross (1/2) (433/500) Z.1 Z.2 (r*(433/500)) Z.1 Z.2 ((1-r)*(433/500)) ∧
  Bulk20.contains cell (1/2) (433/500) (Z.1-Z.1) (Z.2-Z.2)
    (r*(433/500)+(1-r)*(433/500))

theorem same (g : inside (433/500) Z) (l : 0<r) (u : r<1) : sample (point (433/500) Z r) := by
  refine ⟨Oblique14.full (by norm_num) (mul_pos l (by norm_num)),extreme g l u,Z,r,
    g,l,u,rfl,real_cross (by norm_num) g l u,?_⟩
  rw [show r*(433/500)+(1-r)*(433/500)=433/500 by ring]
  norm_num [Bulk20.contains,cell]

theorem same_arm {z : ℝ} (i : Fin 3) (lo : 0≤z) (hi : z≤1) :
    sample (point (433/500) (J (433/500) (1-255*z/256) i) (1/2-127*z/256)) :=
  same (inner (by norm_num) (by linarith) (by linarith) i) (by linarith) (by linarith)

theorem examples : sample (center (433/500)) ∧
    ∀ i, sample (outer (433/500) (1/256) i) :=
  ⟨same (by norm_num [inside,middle]) (by norm_num) (by norm_num),
   fun i => same (inner (by norm_num) (by norm_num) (by norm_num) i) (by norm_num) (by norm_num)⟩

#print axioms examples
#print axioms same_arm
#print axioms extreme
end Five.Need26
