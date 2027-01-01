import Axis20Patch
/-! A simultaneous fivefold increase in the guaranteed common
tolerance across the entire chart. -/
noncomputable section
namespace Five.Axis20
open Tetra FourVertex Real Box7 Oblique14
open Trial16 (deviation view)
open Passage17 (dev)
set_option maxRecDepth 31000
set_option maxHeartbeats 4800000
variable {a h x y u p q v : ℝ}

def radius (h : ℝ) := max 0.00005 (Passage17.radius h)

lemma centered (m : Base a h) (g : dev x y u p q v ≤ 0.00005)
    (l : 0.8658804≤h) (zone : 0.8659254≤h ∨ |a-0.5|≤0.000135) :
    Budget a h x y u p q v 0.000275 := by
  simp only [dev,deviation,max_le_iff,abs_le] at g
  have t : h≤0.86602541 := by nlinarith only [m.left,m.right,sq_nonneg (a-1/2)]
  have bound {R : ℝ} (k : |a-0.5|≤R) : |x+p-2*X a|≤0.0001+2*R/3 := by
    unfold X
    rw [abs_le];constructor <;>linarith only [g,abs_le.mp k]
  have top {r : ℝ} (k : r≤h) (k1 : r≤0.86599) :
      |y+q-2*Y h| ≤ 0.00010001+2*(0.86602541-r)/3 := by
    unfold Y
    rw [abs_le];constructor <;>linarith only [g,t,k,k1]
  refine ⟨m,by norm_num,?_,?_,?_,?_,?_⟩
  · rcases zone with z|z
    · have av : |a-0.5|≤0.000174 := by
        rw [abs_le];constructor <;>
          nlinarith only [m.left,m.right,z,sq_nonneg (a-0.500174),sq_nonneg (a-0.499826),
            pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.8659254) z 2]
      have d := pow_le_pow_left₀ (abs_nonneg _) (bound av) 2
      have e := pow_le_pow_left₀ (abs_nonneg _) (top z (by norm_num)) 2
      rw [sq_abs] at d e
      linarith only [d,e]
    have d := pow_le_pow_left₀ (abs_nonneg _) (bound z) 2
    have e := pow_le_pow_left₀ (abs_nonneg _) (top l (by norm_num)) 2
    rw [sq_abs] at d e
    linarith only [d,e]
  · have p0 : |p-x|≤0.0001 := by rw [abs_le];constructor <;> linarith only [g]
    have q0 : |q-y|≤0.0001 := by rw [abs_le];constructor <;> linarith only [g]
    have e := pow_le_pow_left₀ (abs_nonneg _) p0 2
    have f := pow_le_pow_left₀ (abs_nonneg _) q0 2
    rw [sq_abs] at e f;linarith only [e,f]
  · have k : |v-u|≤0.0001 := by rw [abs_le];constructor <;> linarith only [g]
    linarith only [k]
  · linarith only [g]
  linarith only [g]

lemma fixed_view (a h : ℝ) (m : dev x y u p q v ≤ 0.00005) :
    fixed (view a h x y u p q v) := by
  simp only [dev,deviation,max_le_iff] at m
  intro i i0 i1
  fin_cases i
  · exact False.elim (i0 rfl)
  · exact False.elim (i1 rfl)
  · exact m.2.1
  · exact m.2.2.1
  · exact m.2.2.2
  · exact m.1.1
  · exact m.1.2.1
  change |-u- -0.64525335| ≤ 0.00005
  rw [show -u- -0.64525335= -(u-0.64525335) by ring,abs_neg]
  exact m.1.2.2

lemma strip_result (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1)
    (ph : 0.0086≤h) (m : dev x y u p q v ≤ 0.00005)
    (hi : h≤0.8659254) (sep : h≤0.8658804 ∨ 0.000135≤|a-0.5|) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  have k := transition (fixed_view a h m) ⟨l,b,ph⟩ hi sep
  rwa [Trial16.view_eq,Meter.reindex] at k

theorem graphic (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ 0.00005) :
    Origin.scale + min (anisotropy a h / 100000) 0.000000014 ≤
      number (hull (family a h x y u p q v)) ∧ rigid (family a h x y u p q v) := by
  by_cases c : 0.8658804≤h ∧ (0.8659254≤h ∨ |a-0.5|≤0.000135)
  · have d := gain (centered ⟨l,b,by linarith only [c.1]⟩ m c.1 c.2)
    exact ⟨le_trans (by linarith only [min_le_left (anisotropy a h/100000) 0.000000014]) d.1,d.2⟩
  have t : h≤0.8659254 := by
    by_contra! j
    exact c ⟨by linarith,.inl j.le⟩
  have s : h≤0.8658804 ∨ 0.000135≤|a-0.5| := by
    by_contra! j
    exact c ⟨j.1.le,.inr j.2.le⟩
  have k := strip_result l b ph m t s
  refine ⟨?_,Shape13.trivial_rigid (by linarith only [k,Origin.scale_interval.2])⟩
  linarith only [k,Origin.scale_interval.2,min_le_right (anisotropy a h/100000) 0.000000014]

theorem comparison (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ radius h) : rigid (family a h x y u p q v) := by
  rcases le_max_iff.mp m with k|k
  · exact (graphic l b ph k).2
  exact Passage17.comparison l b ph k

theorem window_test (m : Passage15.Window a h x y u p q v)
    (k : dev x y u p q v ≤ radius h) : Passage13.sufficient (family a h x y u p q v) := by
  have z := (lt_min_iff.mp m.lower).1
  have g : 0.0086≤h := by linarith only [z,le_max_left (1:ℝ) (Chord15.chord x y u p q v)]
  have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.cross.ph m.cross.pu
  exact (Disk13.at_least dim (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (comparison m.cross.l m.cross.b g k).1
#print axioms centered
#print axioms graphic
#print axioms comparison
#print axioms window_test
end Five.Axis20
