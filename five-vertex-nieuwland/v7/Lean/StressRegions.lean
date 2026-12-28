import Retained
import RatGrid

/-! Certified neighborhoods of two retained rational shapes. An explicit
inscribed ball controls the loss for independent vertex perturbations. -/
noncomputable section
namespace Five.Stress
open Tetra FourVertex Meter Box7 Metric Real
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

def site (q : Fin 8 → ℤ) := Cells.geom (Cells.grid 1000000000000 q)
def centre : Space := !₂[1/2,0,0]
private def bipyramid (r s t : ℝ) : Solid :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[1/2,r,0],!₂[1/2,-s,t],!₂[1/2,-s,-t]]

private lemma linear_control {a b c : ℝ} (h : a^2+b^2+c^2 ≤ 0.203^2)
    (p q r d : ℝ) (e : (p^2+q^2+r^2)*0.203^2 ≤ d^2) (pos : 0 ≤ d) :
    p*|a| + q*b+r*|c| ≤ d := by
  apply le_of_sq_le_sq _ pos
  have s := mul_le_mul_of_nonneg_left h (show 0 ≤ p^2+q^2+r^2 by positivity)
  have z : (p*|a| + q*b+r*|c|)^2 ≤ (p^2+q^2+r^2)*(|a|^2+b^2+|c|^2) := by
    linarith only [sq_nonneg (p*b-q*|a|),sq_nonneg (p*|c| - r*|a|),sq_nonneg (q*|c| - r*b)]
  rw [sq_abs,sq_abs] at z
  exact z.trans (s.trans e)

private lemma inscribed (r s t : ℝ) (hr : 0.4474 ≤ r) (hs : 0.2237 ≤ s)
    (ht : 0 < t) (width : (r+s)/t ≤ 1.733) :
    closedBall centre 0.203 ⊆ hull (bipyramid r s t) := by
  intro x hx
  have d : (x 0-1/2)^2+x 1^2+x 2^2 ≤ (0.203:ℝ)^2 := by
    have q := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx) 2
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at q
    simp only [Real.dist_eq,sq_abs] at q
    simpa [centre] using q
  let a := x 0-1/2
  let b := x 1
  let c := x 2
  let f := 1-2*|a|
  have pf : 0 ≤ f := by
    have q := linear_control d 1 0 0 0.5 (by norm_num) (by norm_num)
    unfold f a;linarith only [q]
  have pos : 0 < r+s := by linarith
  let u := (b+s*f)/(r+s)
  let v := c/t
  have pu : 0 ≤ u := by
    apply div_nonneg _ pos.le
    have q := linear_control d 0.4474 (-1) 0 0.2237 (by norm_num) (by norm_num)
    have k : 0 ≤ b+0.2237*f := by unfold f b a;linarith only [q]
    linarith only [k,mul_le_mul_of_nonneg_right hs pf]
  have bound : b+(r+s)*|v| ≤ r*f := by
    have q := linear_control d 0.8948 1 1.733 0.4474 (by norm_num) (by norm_num)
    have k : b+1.733*|c| ≤ 0.4474*f := by unfold f a b c;linarith only [q]
    unfold v
    rw [abs_div,abs_of_pos ht,←mul_div_assoc,mul_comm (r+s),mul_div_assoc]
    linarith only [k,mul_le_mul_of_nonneg_right hr pf,mul_le_mul_of_nonneg_left width (abs_nonneg c)]
  have eu : (r+s)*u=b+s*f := mul_div_cancel₀ _ pos.ne'
  have ev : t*v=c := mul_div_cancel₀ _ ht.ne'
  have gap : |v| ≤ f-u := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [eu,bound]
  let w : Vertex → ℝ := ![|a| - a,|a| + a,u,(f-u+v)/2,(f-u-v)/2]
  have total : ∑ i,w i=1 := by simp [w,f,Fin.sum_univ_five];ring
  have nn (i : Vertex) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> norm_num [w] <;>
      linarith only [abs_le.mp gap,pu,le_abs_self a,neg_le_abs a]
  have eq : (∑ i,w i • bipyramid r s t i)=x := by
    ext i
    fin_cases i <;> norm_num [w,bipyramid,Fin.sum_univ_five]
    · unfold f; linarith only [show a=x 0-1/2 from rfl]
    · linarith only [eu,show b=x 1 from rfl]
    · linarith only [ev,show c=x 2 from rfl]
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nn total fun i _ => subset_convexHull _ _ (Set.mem_range_self i)

theorem reserve {q : Fin 8 → ℤ} (h : q = fixedQ ∨ q = freeQ) :
    closedBall centre 0.203 ⊆ hull (site q) := by
  rcases h with rfl|rfl
  · have e : site fixedQ = bipyramid 0.447407475903 0.223703737951 0.387466239975 := by
      funext i;ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [site,fixedQ,Cells.grid,Cells.geom,Cells.data,bipyramid]
    rw [e]; exact inscribed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have e : site freeQ = bipyramid 0.447422403373 0.223711201687 0.387479167543 := by
      funext i;ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [site,freeQ,Cells.grid,Cells.geom,Cells.data,bipyramid]
    rw [e]; exact inscribed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem full {q : Fin 8 → ℤ} (h : q = fixedQ ∨ q = freeQ) : Full (site q) :=
  ⟨centre,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (closedBall_mem_nhds centre (by norm_num : (0:ℝ)<0.203)) (reserve h))⟩

theorem score {q : Fin 8 → ℤ} (h : q = fixedQ ∨ q = freeQ) :
    1.007223889356 ≤ number (hull (site q)) := by
  have f := full h
  rcases h with rfl|rfl
  · exact le_trans (by norm_num) (lower f (by norm_num) (of_card fixed_verified))
  · exact le_trans (by norm_num) (lower f (by norm_num) (of_card free_verified))

theorem regions {q : Fin 8 → ℤ} (h : q = fixedQ ∨ q = freeQ) {W : Solid}
    (d : dist W (site q) ≤ 0.0000000064) :
    Full W ∧ Origin.scale < number (hull W) := by
  have u : dist W (site q) < 0.0000000316*0.203 := by linarith only [d]
  have p : 0 < (0.0000000316:ℝ) := by norm_num
  obtain ⟨l,r⟩ := Bracket.persist p (by norm_num) (ball_subset_closedBall.trans (reserve h)) u
  have a : (0:ℝ)<1-0.0000000316 := by norm_num
  have b : (0:ℝ)<1+0.0000000316 := by norm_num
  have w := Bracket.inflate a (full h) l
  have k : (1.0072238255:ℝ)*(1+0.0000000316)/(1-0.0000000316) < number (hull (site q)) :=
    lt_of_lt_of_le (by norm_num) (score h)
  have m : (1.0072238255:ℝ) ≤ number (hull W) :=
    le_csSup (bdd w) (Bracket.nested (full h) a b l r (by norm_num) k)
  exact ⟨w,lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) m⟩
#print axioms reserve
#print axioms score
#print axioms regions
end Five.Stress
