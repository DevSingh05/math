import Scalene14General
/-! An altitude-dependent lower bound for a triangular equator
with two arbitrary heights above a common, possibly displaced foot. -/
noncomputable section
namespace Five.Scalene14
open Tetra FourVertex Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000
variable {a h x y u l r z : ℝ}

lemma project (g : Gate r z) (v : Valid a h x y u l) (hh : h≤0.22)
    (zx : 2*max x (1-x) ≤ z) (zy : 2*max y (h-y) ≤ z*h)
    (zu : 2*max u l ≤ z*(u+l)) :
    Witness (body a h x y u l) (1/cost r h) := by
  rcases le_total (u+l) (h/r) with m|m
  · exact short g v hh m zy zu
  rcases le_total (u+l) r with w|w
  · exact medium g v m w
  exact tall g v w zx zu

theorem ratio (g : Gate r z) (v : Valid a h x y u l)
    (zx : 2*max x (1-x) ≤ z) (zy : 2*max y (h-y) ≤ z*h)
    (zu : 2*max u l ≤ z*(u+l)) :
    r/(r^2+h) ≤ number (hull (body a h x y u l)) := by
  have f : Meter.Full (body a h x y u l) := full v.ph v.pu
  have rp := g.pr
  have ph := v.ph
  rcases le_total h 0.22 with hh|hh
  · have eq : r/(r^2+h)=1/cost r h := by
      have p : 0 < r+h/r := by positivity
      unfold cost
      field_simp
    rw [eq]
    exact Five.lower f (by unfold cost;positivity) (project g v hh zx zy zu)
  have lo := g.bounds.1
  have k : r ≤ r^2+h := by nlinarith only [hh,lo]
  exact ((div_le_one (by positivity)).mpr k).trans (Uniform.above_one _ f).le

theorem all_heights (v : Valid a h x y u l) :
    R/(0.8+h) ≤ number (hull (body a h x y u l)) := by
  have g : Gate R 2 := by
    refine ⟨⟨by linarith only [Rb.1],by linarith only [Rb.2]⟩,by norm_num,?_⟩
    rw [Rsq];norm_num
  rw [←Rsq]
  apply ratio g v
  · have m : max x (1-x) ≤ 1 := max_le v.rx.2 (by linarith only [v.rx.1])
    linarith only [m]
  · exact mul_le_mul_of_nonneg_left (max_le v.ry.2 (sub_le_self _ v.ry.1)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (max_le (by linarith only [v.pl]) (by linarith only [v.pu])) (by norm_num)

theorem thin (v : Valid a h x y u l) (small : h ≤ 0.088) :
    1.00723 ≤ number (hull (body a h x y u l)) ∧ passes (hull (body a h x y u l)) Origin.scale := by
  have m : 1.00723 ≤ number (hull (body a h x y u l)) := by
    apply le_trans _ (all_heights v)
    apply (le_div_iff₀ (by linarith only [v.ph] : 0<0.8+h)).mpr
    linarith only [Rb.1,small]
  exact ⟨m,Uniform.passes_below (full v.ph v.pu) (by linarith only [Origin.scale_interval.1])
    (by linarith only [m,Origin.scale_interval.2])⟩

theorem balanced (v : Valid a h x y u l) (small : h≤0.154)
    (px : 1/3≤x ∧ x≤2/3) (py : h/3≤y ∧ y≤2*h/3)
    (heights : u≤2*l ∧ l≤2*u) :
    1.0073 ≤ number (hull (body a h x y u l)) ∧ passes (hull (body a h x y u l)) Origin.scale := by
  have g : Gate 0.8 (4/3) := by constructor <;> norm_num
  have m := ratio g v
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [px])
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [py])
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [heights])
  have k : 1.0073 ≤ number (hull (body a h x y u l)) :=
    le_trans ((le_div_iff₀ (by linarith only [v.ph] : (0:ℝ)<0.8^2+h)).mpr (by linarith only [small])) m
  exact ⟨k,Uniform.passes_below (full v.ph v.pu) (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩

#print axioms project
#print axioms ratio
#print axioms all_heights
#print axioms thin
#print axioms balanced
end Five.Scalene14
