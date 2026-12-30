import Core16Band
import Core16Bands
import Core16Cross
/-! Two exchanges, an adjustable third vertex and a localization in
the eight-coordinate pole chart. -/
noncomputable section
namespace Five.Core16
open Tetra FourVertex Real Oblique14 Box7
set_option maxHeartbeats 4800000
set_option maxRecDepth 28000
variable {a h x y u p q v s k l d e t : ℝ}

inductive Covers (a h x y u p q v : ℝ) : Prop
  | image {s k l d e t : ℝ} (m : Lens s k l d e) (ps : 1.007224≤s)
      (ph : 0<h) (pu : 0<u) (sg : t^2=1)
      (top : Inside a h k l d e a h 0)
      (low : Inside a h k l d e x y (t*(-u)))
      (high : Inside a h k l d e p q (t*v))
  | edge {k : ℝ} (ph : 0<h) (pu : 0<u) (lo : 0.014397≤k) (fix : k*h=1-2*a)
      (r : Fits k x y u p q v a h)
  | apex {k : ℝ} (ph : 0<h) (pu : 0<u) (lo : 0.014397≤k) (fix : k*h=1-a^2-h^2)
      (low : Pivot.Inside a h k (Pivot.D a h k) (Pivot.E h k) x y (-u))
      (high : Pivot.Inside a h k (Pivot.D a h k) (Pivot.E h k) p q v)
  | endSwap (lo : 0.48≤a) (hi : a≤0.4933) (l : 0.81≤h) (r : h≤0.92)
      (low : Window x y u) (high : Window p q v)
  | apexSwap (al : 0.49≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8588)
      (g : Pivot.Pole x y u) (j : Pivot.Pole p q v)
  | slide (l : 0.81≤h) (r : h≤0.8661) (a1 : Slide.Pole x y u) (b1 : Slide.Pole p q v)
      (ok : Slide.Choice a y u q v)

theorem lower (m : Covers a h x y u p q v) :
    1.007224 ≤ number (hull (family a h x y u p q v)) := by
  cases m with
  | image m ps ph pu sg top lo hi => exact ps.trans (test m ph pu sg top lo hi)
  | edge ph pu lo f r => exact (threshold lo).trans (involution ph pu (by linarith) f r)
  | apex ph pu lo f x y => exact (threshold lo).trans (Pivot.swap ph pu (by linarith) f x y)
  | endSwap lo hi l r a1 b1 => exact (both lo hi l r a1 b1).1
  | apexSwap al ah hl hu g j => exact Pivot.box al ah hl hu g j
  | slide l r a1 b1 ok => exact le_trans (by norm_num) (Slide.bands l r a1 b1 ok)

theorem disk (m : Covers a h x y u p q v) (ph : 0<h) (pu : 0<u) :
    Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full ph pu)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
      (le_trans (by linarith only [Origin.scale_interval.2]) (lower m))

def Focus (x y u : ℝ) := 0.475≤x ∧ x≤0.56 ∧ 0.2867≤y ∧ y≤0.30 ∧ 0<u ∧ u≤0.6455

theorem localize (al : 0.46≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8661)
    (g : Focus x y u) (j : Focus p q v)
    (bad : ¬Covers a h x y u p q v) : 0.4986<a ∧ 0.8588<h := by
  have sw {x y u : ℝ} (s : Focus x y u) : Slide.Pole x y u := by
    unfold Focus at s
    unfold Slide.Pole;split_ands <;> linarith only [s]
  have pv {x y u : ℝ} (s : Focus x y u) : Pivot.Pole x y u := by
    unfold Focus at s
    unfold Pivot.Pole;split_ands <;> linarith only [s]
  have a0 : 0.4986<a := by
    by_contra! k
    apply bad
    apply Covers.slide (by linarith) hu (sw g) (sw j)
    have e : 0.444*u≤y := by unfold Focus at g;linarith only [g]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨al,k,.inl e⟩))))))
  refine ⟨a0,?_⟩
  by_contra! k
  exact bad (.apexSwap (by linarith only [a0]) ah hl k (pv g) (pv j))

theorem central_test (al : 0.46≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8661)
    (g : Focus x y u) (j : Focus p q v)
    (cut : a≤0.4986 ∨ h≤0.8588) : Passage13.sufficient (family a h x y u p q v) := by
  apply disk _ (by linarith) g.2.2.2.2.1
  by_contra bad
  have t := localize al ah hl hu g j bad
  rcases cut with w|w <;> linarith only [w,t]
#print axioms lower
#print axioms disk
#print axioms central_test
#print axioms localize
end Five.Core16
