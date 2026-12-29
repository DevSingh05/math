import GlobalAttempt
/-! Affine forms with a rigorous nonlinear remainder on the real
eight-dimensional unit cube. Integer operations suffice throughout. -/
namespace Five.Cam
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Coord := Fin 8
abbrev Shift := Coord → ℝ
structure J where
  c : ℤ
  v : Coord → ℤ
  e : ℤ

def size (a : J) : ℤ :=
  |a.v 0| + |a.v 1| + |a.v 2| + |a.v 3| + |a.v 4| + |a.v 5| + |a.v 6| + |a.v 7|
def low (a : J) : ℤ := a.c-size a-a.e
def con (n : ℤ) : J := ⟨n,fun _ => 0,0⟩
def plus (a b : J) : J := ⟨a.c+b.c,fun i => a.v i+b.v i,a.e+b.e⟩
def sub (a b : J) : J := ⟨a.c-b.c,fun i => a.v i-b.v i,a.e+b.e⟩
def mul (a b : J) : J :=
  ⟨a.c*b.c,fun i => a.c*b.v i+b.c*a.v i,
    |a.c| *b.e + |b.c| *a.e + (size a+a.e)*(size b+b.e)⟩
instance : Add J := ⟨plus⟩
instance : Sub J := ⟨sub⟩
instance : Mul J := ⟨mul⟩

noncomputable section
def part (x : Shift) (a : J) := ∑ i, (a.v i:ℝ)*x i
def val (x : Shift) (a : J) := (a.c:ℝ)+part x a
def cube (x : Shift) := ∀ i, |x i| ≤ 1
def Has (x : Shift) (a : J) (t : ℝ) := |t - val x a| ≤ a.e

variable {x : Shift} {a b : J} {p q : ℝ}

lemma part_bound (k : cube x) (a : J) : |part x a| ≤ size a := by
  have aux : (size a:ℝ) = ∑ i, |(a.v i:ℝ)| := by
    simp only [size,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    norm_num
    ring
  rw [aux]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (k i)

lemma Has.control (h : Has x a p) (k : cube x) : |p-a.c| ≤ (size a:ℝ)+a.e := by
  unfold Has val at h
  linarith only [h,part_bound k a,abs_sub_le p (a.c+part x a) a.c,
    show |(a.c:ℝ)+part x a-a.c|=|part x a| by rw [add_sub_cancel_left]]

lemma Has.actual (a : J) (h : a.e=0) (x : Shift) : Has x a (val x a) := by
  simp [Has,h]
lemma Has.const (n : ℤ) (x : Shift) : Has x (con n) n := by simp [Has,val,part,con]

lemma Has.add (s : Has x a p) (t : Has x b q) : Has x (a+b) (p+q) := by
  have l : val x (a+b) = val x a+val x b := by
    change val x (plus a b) = _
    simp only [val,part,plus,Int.cast_add,add_mul,Finset.sum_add_distrib];ring
  rw [Has,l,show (a+b).e=a.e+b.e from rfl,Int.cast_add]
  convert abs_add_le (p-val x a) (q-val x b) |>.trans (add_le_add s t) using 2
  ring

lemma Has.sub (s : Has x a p) (t : Has x b q) : Has x (a-b) (p-q) := by
  have l : val x (a-b) = val x a-val x b := by
    change val x (Cam.sub a b) = _
    simp only [val,part,Cam.sub,Int.cast_sub,sub_mul,Finset.sum_sub_distrib];ring
  rw [Has,l,show (a-b).e=a.e+b.e from rfl,Int.cast_add]
  rw [show p-q-(val x a-val x b)=(p-val x a)-(q-val x b) by ring]
  exact (abs_sub _ _).trans (add_le_add s t)

lemma Has.mul (s : Has x a p) (t : Has x b q) (k : cube x) : Has x (a*b) (p*q) := by
  have l : val x (a*b) = (a.c:ℝ)*b.c+a.c*part x b+b.c*part x a := by
    change val x (Cam.mul a b) = _
    simp only [val,part,Cam.mul,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    ring
  have u := mul_le_mul (s.control k) (t.control k) (abs_nonneg _) ((abs_nonneg _).trans (s.control k))
  have v := mul_le_mul_of_nonneg_left t (abs_nonneg (a.c:ℝ))
  have w := mul_le_mul_of_nonneg_left s (abs_nonneg (b.c:ℝ))
  rw [← abs_mul] at u v w
  have e : p*q-val x (a*b) = a.c*(q-val x b)+b.c*(p-val x a)+(p-a.c)*(q-b.c) := by
    rw [l];unfold val;ring
  rw [Has,e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  change _ ≤ ((Cam.mul a b).e:ℝ)
  simp only [Cam.mul,Int.cast_mul,Int.cast_add,Int.cast_abs]
  exact add_le_add (add_le_add v w) u

lemma Has.pos (s : Has x a p) (k : cube x) (h : 0 < low a) : 0 < p := by
  have l : (0:ℝ) < (a.c:ℝ) - size a - a.e := by unfold low at h;exact_mod_cast h
  linarith only [l,(abs_le.mp (s.control k)).1]
#print axioms Has.mul
end
end Five.Cam
