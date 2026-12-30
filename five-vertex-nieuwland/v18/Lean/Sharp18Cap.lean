import Sharp18Tune
/-! A second cap for each barycentric coordinate. The three thresholds
are controlled jointly by the shortest equatorial edge. -/
noncomputable section
namespace Five.Sharp18
open Tetra FourVertex Real Focus18
set_option maxHeartbeats 5900000
set_option maxRecDepth 34000
variable {a h x y u p q v d e : ℝ}

def g0 (a : ℝ) := clip (1-a-a)
def g1 (a h : ℝ) := clip (c a h-(1-a))
def g2 (a h : ℝ) := clip (a-c a h)
def deficit (a h : ℝ) := 1-a^2-h^2
def sum (a h : ℝ) := threshold (g0 a)+threshold (g1 a h)+threshold (g2 a h)

def missedAt (a h x y u : ℝ) :=
    A a h x y < threshold (g1 a h)*u ∧
    B a h x y < threshold (g2 a h)*u ∧
    y < threshold (g0 a)*u

theorem missedAt_of_residual (m : Sharp18.residual a h x y u) :
    missedAt a h x y u := by
  refine ⟨lt_of_not_ge ?_,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · exact fun k => m.2 (.inr (.inl ⟨_,bound _ _,k⟩))
  · exact fun k => m.2 (.inr (.inr ⟨_,bound _ _,k⟩))
  exact fun k => m.2 (.inl ⟨_,bound _ _,k⟩)

lemma parts (f : Base a h) (ah : a≤1/2) :
    g1 a h = min (deficit a h) 0.006 ∧ min (deficit a h) 0.006 ≤ g0 a+g2 a h := by
  have u : 0≤a-c a h := by unfold c;linarith only [f.oth]
  have v : 0≤1-a-a := by linarith only [ah]
  have e : c a h-(1-a) = -deficit a h := by unfold c deficit;ring
  have p : 0≤deficit a h := by unfold deficit;linarith only [f.side]
  unfold g0 g1 g2 clip
  rw [e,abs_neg,abs_of_nonneg p,abs_of_nonneg u,abs_of_nonneg v]
  have z : deficit a h = (1-a-a)+(a-c a h) := by linarith only [e]
  constructor
  · rfl
  rcases le_total (1-a-a) 0.006 with a0|a0 <;> rcases le_total (a-c a h) 0.006 with b|b
  · rw [min_eq_left a0,min_eq_left b,←z];exact min_le_left _ _
  · rw [min_eq_left a0,min_eq_right b];linarith only [v,min_le_right (deficit a h) 0.006]
  · rw [min_eq_right a0,min_eq_left b];linarith only [u,min_le_right (deficit a h) 0.006]
  rw [min_eq_right a0,min_eq_right b];linarith only [min_le_right (deficit a h) 0.006]

lemma sum_bound (f : Base a h) (ah : a≤1/2) :
    sum a h ≤ 1.42902-19.6*min (deficit a h) 0.006 := by
  unfold sum threshold
  linarith only [parts f ah]

def cap (u v μ r : ℝ) := min (r*u) (r*v-μ)
def size (a h d e u v : ℝ) :=
    cap u v (-h*d-(1-a)*e) (threshold (g1 a h)) +
    cap u v (h*d-a*e) (threshold (g2 a h)) +
    cap u v e (threshold (g0 a)) - h

def simplex (a h x y u p q v : ℝ) :=
    A a h x y < cap u v (-h*(p-x)-(1-a)*(q-y)) (threshold (g1 a h)) ∧
    B a h x y < cap u v (h*(p-x)-a*(q-y)) (threshold (g2 a h)) ∧
    y < cap u v (q-y) (threshold (g0 a))

lemma corner : simplex a h x y u p q v ↔ missedAt a h x y u ∧ missedAt a h p q v := by
  simp only [simplex,missedAt,A,B,cap,lt_min_iff]
  constructor <;> intro z <;> split_ands <;> linarith only [z]

lemma positive (m : simplex a h x y u p q v) : 0<size a h (p-x) (q-y) u v := by
  unfold simplex at m
  unfold size
  linarith only [m,total a h x y]

lemma cap_aux (u v z r : ℝ) : 2*cap u v z r ≤ r*(u+v)-z := by
  unfold cap
  linarith only [min_le_left (r*u) (r*v-z),min_le_right (r*u) (r*v-z)]

theorem price (f : Base a h) (ah : a≤1/2) (pt : 0<u+v) :
    2*size a h d e u v ≤ (1.42902-19.6*min (deficit a h) 0.006)*(u+v)-2*h := by
  have l := mul_le_mul_of_nonneg_right (sum_bound f ah) pt.le
  unfold sum at l
  unfold size
  linarith only [l,cap_aux u v (-h*d-(1-a)*e) (threshold (g1 a h)),
    cap_aux u v (h*d-a*e) (threshold (g2 a h)),cap_aux u v e (threshold (g0 a))]
#print axioms price
#print axioms corner
end Five.Sharp18
