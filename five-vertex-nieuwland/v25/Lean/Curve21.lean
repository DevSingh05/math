import Six21
/-! An upper bound on the excess over linear interpolation.
A maximum preserves the same bound, and sums add the coefficients. -/
noncomputable section
namespace Five.Curve21
open Tetra FourVertex Real Support21
open scoped RealInnerProductSpace
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
variable {k m x y r : ℝ} {f g : ℝ → ℝ}

def mix (t x y : ℝ) := (1-t)*x+t*y
def control (k : ℝ) (f : ℝ → ℝ) :=
  ∀ x y t : ℝ, 0≤t → t≤1 → f (mix t x y) ≤ mix t (f x) (f y) + k*(t*(1-t)*(x-y)^2)

lemma poly (a b c : ℝ) (m : -k ≤ a) :
    control k (fun x => a*x^2+b*x+c) := by
  intro x y t p q
  have z := mul_le_mul_of_nonneg_right m
    (mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (sq_nonneg (x-y)))
  unfold mix
  linarith only [z]

lemma linear (a b : ℝ) : control 0 (fun x => a*x+b) := by
  intro x y t _ _
  unfold mix
  apply le_of_eq
  ring

lemma constant (k v : ℝ) (p : 0≤k) : control k (fun _ => v) := by
  intro x y t h l
  have z := mul_nonneg p (mul_nonneg (mul_nonneg h (sub_nonneg.mpr l)) (sq_nonneg (x-y)))
  unfold mix
  linarith only [z]

lemma control.add (u : control k f) (v : control m g) : control (k+m) (fun x => f x+g x) := by
  intro x y t h l
  specialize u x y t h l
  specialize v x y t h l
  unfold mix at *
  linarith only [u,v]

lemma control.max (u : control k f) (v : control k g) : control k (fun x => max (f x) (g x)) := by
  intro x y t h l
  refine max_le ((u x y t h l).trans ?_) ((v x y t h l).trans ?_)
  · exact add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr l))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h)) _
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr l))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h)) _

lemma control.raise (u : control k f) (n : k≤m) : control m f := by
  intro x y t h l
  exact (u x y t h l).trans (add_le_add_right (mul_le_mul_of_nonneg_right n
    (mul_nonneg (mul_nonneg h (sub_nonneg.mpr l)) (sq_nonneg (x-y)))) _)

def ray (A B : Space) (x : ℝ) := A+x • B

lemma dot (A B F G : Space) (b : -k≤⟪G,B⟫) :
    control k (fun x => ⟪ray F G x,ray A B x⟫) := by
  have e : (fun x => ⟪ray F G x,ray A B x⟫) =
      (fun x : ℝ => ⟪G,B⟫*x^2+(⟪F,B⟫+⟪G,A⟫)*x+⟪F,A⟫) := by
    funext x
    simp only [ray,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [e]
  exact poly _ _ _ b

lemma peak_path (U A B F G : Space) (b : -k≤⟪G,B⟫) (p : 0≤k) :
    control k (fun x => peak U (ray A B x) (ray F G x)) := by
  have h := dot U 0 F G (k:=k) (by simpa using p)
  have w : control k (fun x => ⟪ray F G x,U⟫) := by simpa only [ray,smul_zero,add_zero] using h
  exact (constant _ _ p).max (w.max (dot A B F G b))

lemma abs_path (A B F G : Space) (b : ⟪G,B⟫=0) :
    control 0 (fun x => |⟪ray F G x,ray A B x⟫|) := by
  have h := dot A B F G (k:=0) (by rw [b,neg_zero])
  have j := dot A B (-F) (-G) (k:=0) (by rw [inner_neg_left,b])
  simpa only [ray,smul_neg,←neg_add,inner_neg_left,←abs_eq_max_neg] using h.max j

lemma between (u : control k f) (v : control 0 (fun x => -g x)) (p : 0≤k)
    {c z : ℝ} (d : |z-c|≤r)
    (a : f (c-r)+k*r^2≤g (c-r)) (b : f (c+r)+k*r^2≤g (c+r)) : f z ≤ g z := by
  have pr := (abs_nonneg _).trans d
  rcases pr.eq_or_lt with e|e
  · subst r
    have q : z=c := sub_eq_zero.mp (by simpa using d)
    simpa [q] using a
  let t := (z-c+r)/(2*r)
  obtain ⟨l,h⟩ := abs_le.mp d
  have t0 : 0≤t := div_nonneg (by linarith) (by positivity)
  have t1 : t≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have j : mix t (c-r) (c+r)=z := by unfold mix t;field_simp;ring
  have m := u (c-r) (c+r) t t0 t1
  have n := v (c-r) (c+r) t t0 t1
  rw [j] at m n
  unfold mix at m n
  have w : t*(1-t)*(c-r-(c+r))^2≤r^2 := by linarith only [sq_nonneg (r*(2*t-1))]
  linarith only [m,n,mul_le_mul_of_nonneg_left w p,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr t1),
    mul_le_mul_of_nonneg_left b t0]
#print axioms between
end Five.Curve21
