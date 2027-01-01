import Focus18Window
/-! Localization after testing all edge orderings on both poles.
The area ratio is relative to the entire equatorial triangle. -/
noncomputable section
namespace Five.Focus18
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 5100000
set_option maxRecDepth 33000
variable {a h x y u p q v d t : ℝ}

def cap (u v z : ℝ) := min (rate*u) (rate*v-z)
def size (a h d t u v : ℝ) :=
    cap u v (-h*d-(1-a)*t) + cap u v (h*d-a*t) + cap u v t - h

def residual (a h x y u p q v : ℝ) : Prop :=
    A a h x y < cap u v (-h*(p-x)-(1-a)*(q-y)) ∧
    B a h x y < cap u v (h*(p-x)-a*(q-y)) ∧
    y < cap u v (q-y)

theorem remainder : residual a h x y u p q v ↔
    narrow a h x y u ∧ narrow a h p q v := by
  simp only [residual,narrow,A,B,cap,lt_min_iff]
  constructor <;> intro z <;> split_ands <;> linarith only [z]

lemma cap_b (u v z : ℝ) :
    2*cap u v z = rate*(u+v)-z-|rate*(u-v)+z| := by
  rcases le_total (rate*u) (rate*v-z) with l|l
  · rw [cap,min_eq_left l,abs_of_nonpos (by linarith only [l])];ring
  rw [cap,min_eq_right l,abs_of_nonneg (by linarith only [l])];ring

theorem identity (a h d t u v : ℝ) :
    2*size a h d t u v = 3*rate*(u+v)-2*h-
      (|rate*(u-v)+(-h*d-(1-a)*t)|+|rate*(u-v)+(h*d-a*t)|+|rate*(u-v)+t|) := by
  unfold size
  linarith only [cap_b u v (-h*d-(1-a)*t),cap_b u v (h*d-a*t),cap_b u v t]

lemma slack (m : residual a h x y u p q v) : 0<size a h (p-x) (q-y) u v := by
  unfold residual at m
  unfold size
  linarith only [m,total a h x y]

theorem scale (f : Base a h) (w : u+v ≤ 1.3125)
    (z : 0<size a h d t u v) :
    (size a h d t u v / h)^2 < 0.0075 := by
  have m := identity a h d t u v
  have b : 2*size a h d t u v ≤ 3*rate*(u+v)-2*h := by
    rw [m]
    exact sub_le_self _ (by positivity)
  have ph : 0<h := by linarith only [f.floor]
  have l : size a h d t u v / h ≤ 0.0865 := by
    rw [div_le_iff₀ ph]
    unfold rate at b
    linarith only [b,w,f.floor]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (div_pos z ph).le l 2) (by norm_num)

theorem center (f : Base a h) (pu : 0<u) (pv : 0<v)
    (hu : u≤0.72) (hv : v≤0.72) (left : middle a h x y) (right : middle a h p q) :
    Covered a h x y u p q v ↔ ¬residual a h x y u p q v := by
  rw [remainder]
  exact precise f pu pv (ample f left hu) (ample f right hv)

theorem restrict (f : Base a h) (pu : 0<u) (pv : 0<v)
    (w : u+v≤1.3125) (l : ready a h x y u) (r : ready a h p q v)
    (bad : ¬Covered a h x y u p q v) :
    residual a h x y u p q v ∧ 0.60405<u ∧ 0.60405<v ∧
    disp a h (p-x) (q-y)<3*rate*(u+v)-2*h ∧
    0<size a h (p-x) (q-y) u v ∧ (size a h (p-x) (q-y) u v / h)^2 < 0.0075 := by
  have d := not_not.mp (fun g => bad ((precise f pu pv l r).mpr g))
  have j := remainder.mpr d
  have m := slack j
  exact ⟨j,(heights f d.1).2,(heights f d.2).2,spread d.1 d.2,m,scale f w m⟩

theorem disk (m : Covered a h x y u p q v) :
    Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full (by linarith only [m.1.floor]) m.2.1)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    ((by linarith only [Origin.scale_interval.2] : Origin.scale ≤ 2509/2491).trans (lower m))

theorem exceptional (w : Passage15.Window a h x y u p q v)
    (lo : 0.49609375≤a) (hi : a≤1/2) (alt : 0.86328125≤h) (ht : u+v≤1.3125)
    (hu : u≤0.72) (hv : v≤0.72) (g : middle a h x y) (k : middle a h p q)
    (no : ¬Passage13.sufficient (family a h x y u p q v)) :
    residual a h x y u p q v ∧ 0.60405<u ∧ 0.60405<v ∧
      (size a h (p-x) (q-y) u v / h)^2 < 0.0075 := by
  have e : Base a h := ⟨by linarith,by linarith,by linarith,w.cross.l,w.cross.b⟩
  obtain ⟨r,j,m,_,_,c⟩ := restrict e w.cross.pu w.cross.pv ht (ample e g hu)
    (ample e k hv) (fun b => no (disk b))
  exact ⟨r,j,m,c⟩
#print axioms lower
#print axioms center
#print axioms identity
#print axioms scale
#print axioms restrict
#print axioms disk
#print axioms exceptional
end Five.Focus18
