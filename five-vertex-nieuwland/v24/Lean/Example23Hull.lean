import Example23Shape
noncomputable section
namespace Five.Example23
open Tetra FourVertex Real
open Bulk20 (contains)
open Segment23 (aperture drift)
set_option maxHeartbeats 6300000
set_option maxRecDepth 39000
variable {a h d e t : ℝ} {D : Plane}

def inner (a h : ℝ) (z : Plane) :=
  0≤z.2 ∧ a*z.2≤h*z.1 ∧ h*z.1+(1-a)*z.2≤h*(1-1/16)

lemma triangle {K : Set Plane} (cv : Convex ℝ K) (Z : Plane)
    (A : Z∈K) (B : ((15/16,0):Plane)+Z∈K) (C : last a h+Z∈K)
    (p : 0<h) (W : Plane) (good : inner a h W) : W+Z∈K := by
  apply Five.triangle cv _ _ _ A B C
  all_goals simp only [last,area,Prod.fst_add,Prod.snd_add]
  all_goals linarith only [p,good.1,good.2.1,good.2.2]

lemma last_inside (m : Position a h D) : inner a h (last a h+top D) := by
  have neg : a*D.2≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [m.al]) (by linarith only [m.yh])
  have pos : 0≤h*D.1 := mul_nonneg (by linarith only [m.hl]) (by linarith only [m.xl])
  have l := mul_le_mul m.hh m.xh (by linarith only [m.xl]) (by norm_num)
  have v := mul_le_mul (show 0.85≤1-a by linarith only [m.ah])
    (show 0.47≤ -D.2 by linarith only [m.yh]) (by norm_num) (by linarith only [m.ah])
  simp only [inner,last,top,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  split_ands <;>linarith only [m.hl,m.yl,neg,pos,l,v]

theorem equal (m : Position a h D) : aperture a h (1/16) D=face a h D := by
  refine Set.Subset.antisymm ?_ (included m)
  have cv : Convex ℝ (face a h D) := convex_convexHull ℝ _
  have elem (i : Vertex) : vertices a h D i ∈ face a h D :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have p : 0<h := by linarith only [m.hl]
  have first (W : Plane) (g : inner a h W) : W∈face a h D := by
    have b : ((15/16,0):Plane)+0∈face a h D := by rw [add_zero];exact elem 3
    have c : last a h+0∈face a h D := by rw [add_zero];exact elem 4
    simpa only [add_zero] using triangle cv 0 (elem 0) b c p W g
  have second (W : Plane) (g : inner a h W) : W+top D∈face a h D :=
    triangle cv (top D) (elem 1) (elem 2) (first _ (last_inside m)) p W g
  rintro Z ⟨w,l,r,g⟩
  let X := Z-w • D
  have h0 := first X g
  have h1 := second X g
  have eq : Z=(1-16*w) • X+(16*w) • (X+top D) := by unfold X top;module
  rw [eq]
  exact cv h0 h1 (by linarith only [r]) (by linarith only [l]) (by ring)

theorem pentagon (loc : contains parent a h d e t) :
    let D := drift cut.cam d e t
    aperture a h cut.mass D=convexHull ℝ (Set.range (vertices a h D)) ∧
    ∀ i, vertices a h D i ∉ convexHull ℝ (vertices a h D '' {j | j≠i}) :=
  ⟨equal (position loc),extreme (position loc)⟩

#print axioms pentagon
end Five.Example23
