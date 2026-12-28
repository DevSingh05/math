import InterlaceRow
import InterlaceGeometry

open Finset Chords Interlace InterlaceRow InterlaceWeights
namespace InterlaceConvex
noncomputable section
variable {ι τ : Type*} [Fintype τ]

/-- The coefficient left on ordinary squared deviations after taking out
    the two quadratic forms on the intermediate paths. -/
def k : ℝ := 1/2 + 4*(13/5)*(1-r)

def bare (x y u v : ℝ) : ℝ :=
  1 - |x| - |y| + (x^2+y^2)/2 + k*(u^2+v^2)

theorem abs_mix {p x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (signs : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |mix p x y| = mix p |x| |y| := by
  unfold mix
  rcases signs with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_nonneg a, abs_of_nonneg b, abs_of_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hq) a) (mul_nonneg hp b))]
  · rw [abs_of_nonpos a, abs_of_nonpos b, abs_of_nonpos
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) a)
        (mul_nonpos_of_nonneg_of_nonpos hp b))]
    ring

theorem square_mix {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y : ℝ) :
    (mix p x y)^2 ≤ mix p (x^2) (y^2) := by
  unfold mix
  linarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sq_nonneg (x-y))]

theorem bare_mix {p x y x' y' : ℝ} (u v u' v' : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : (0 ≤ x ∧ 0 ≤ x') ∨ (x ≤ 0 ∧ x' ≤ 0))
    (hy : (0 ≤ y ∧ 0 ≤ y') ∨ (y ≤ 0 ∧ y' ≤ 0)) :
    bare (mix p x x') (mix p y y') (mix p u u') (mix p v v') ≤
    mix p (bare x y u v) (bare x' y' u' v') := by
  unfold bare
  rw [abs_mix hp hq hx, abs_mix hp hq hy]
  have hk : 0 ≤ k := by norm_num [k,r]
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (square_mix hp hq u u') (square_mix hp hq v v')) hk
  have g := add_le_add (square_mix hp hq x x') (square_mix hp hq y y')
  unfold mix at *
  linarith only [h,g]

variable (I : Finset ι) (c : ι → ℝ) (l₀ r₀ l₁ r₁ : ι → τ → τ)

/-- x and y are the original paths. The two further arguments u and v are
    their deviations from the common centres, which also vary affinely. -/
def energy (x y u v : τ → ℝ) : ℝ :=
  (∑ t, bare (x t) (y t) (u t) (v t)) +
  middle * (form univ I c l₁ r₁ u + form univ I c l₁ r₁ v) +
  γ * form univ I c l₀ r₀ (u+v) + parent * form univ I c l₁ r₁ (u+v)

def blend (p : ℝ) (x y : τ → ℝ) (t : τ) := mix p (x t) (y t)

omit [Fintype τ] in
theorem blend_add (p : ℝ) (x y a b : τ → ℝ) :
    blend p x a + blend p y b = blend p (x+y) (a+b) := by
  funext t
  simp only [blend, Pi.add_apply, mix]
  ring

theorem convex (psd₀ : ∀ z, 0 ≤ form univ I c l₀ r₀ z)
    (psd₁ : ∀ z, 0 ≤ form univ I c l₁ r₁ z)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y u v x' y' u' v' : τ → ℝ)
    (hx : ∀ t, (0 ≤ x t ∧ 0 ≤ x' t) ∨ (x t ≤ 0 ∧ x' t ≤ 0))
    (hy : ∀ t, (0 ≤ y t ∧ 0 ≤ y' t) ∨ (y t ≤ 0 ∧ y' t ≤ 0)) :
    energy I c l₀ r₀ l₁ r₁ (blend p x x') (blend p y y') (blend p u u') (blend p v v') ≤
    mix p (energy I c l₀ r₀ l₁ r₁ x y u v) (energy I c l₀ r₀ l₁ r₁ x' y' u' v') := by
  have hb := sum_le_sum (s := (univ : Finset τ))
    (fun t _ => bare_mix (u t) (v t) (u' t) (v' t) hp hq (hx t) (hy t))
  simp only [mix, sum_add_distrib, ← mul_sum] at hb
  have hm := mul_le_mul_of_nonneg_left (add_le_add
    (Chords.convex univ I c l₁ r₁ psd₁ hp hq u u')
    (Chords.convex univ I c l₁ r₁ psd₁ hp hq v v')) (by norm_num [middle,r] : 0 ≤ middle)
  have hg := mul_le_mul_of_nonneg_left
    (Chords.convex univ I c l₀ r₀ psd₀ hp hq (u+v) (u'+v')) (by norm_num [γ,B,e] : 0 ≤ γ)
  have ha := mul_le_mul_of_nonneg_left
    (Chords.convex univ I c l₁ r₁ psd₁ hp hq (u+v) (u'+v'))
      (by norm_num [parent,B,e] : 0 ≤ parent)
  unfold energy
  rw [blend_add]
  unfold blend
  unfold mix at *
  linarith only [hb,hm,hg,ha]

def deviation (x : τ → ℝ) (a : ℝ) (t : τ) := x t-a

theorem centered (l r : ι → τ → τ) (x : τ → ℝ) (a : ℝ) :
    form univ I c l r (deviation x a) =
    ∑ t, ((x t-a)^2 + ∑ i ∈ I, c i * gain (x (l i t)) (x t) (x (r i t))) := by
  simp only [form, deviation, translated]

/-- Expansion of the convex functional as the cost and both corrections
    on the original, uncentred paths. -/
theorem expansion (x y : τ → ℝ) (a b : ℝ) :
    energy I c l₀ r₀ l₁ r₁ x y (deviation x a) (deviation y b) =
    ∑ t, (1 - |x t| - |y t| + ((x t)^2+(y t)^2)/2 +
      (1/2+4*(13/5))*((x t-a)^2+(y t-b)^2) + B*(x t+y t-a-b)^2 +
      γ * (∑ i ∈ I, c i * gain ((x+y) (l₀ i t)) ((x+y) t) ((x+y) (r₀ i t))) +
      ∑ i ∈ I, c i * joint x y middle parent (l₁ i t) t (r₁ i t)) := by
  have ha : deviation x a + deviation y b = deviation (x+y) (a+b) := by
    funext t
    simp only [deviation, Pi.add_apply]
    ring
  unfold energy
  rw [ha, centered, centered, centered, centered, ← sum_add_distrib, mul_sum,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have hj : (∑ i ∈ I, c i * joint x y middle parent (l₁ i t) t (r₁ i t)) =
      middle * ((∑ i ∈ I, c i * gain (x (l₁ i t)) (x t) (x (r₁ i t))) +
                (∑ i ∈ I, c i * gain (y (l₁ i t)) (y t) (y (r₁ i t)))) +
      parent * (∑ i ∈ I, c i * gain ((x+y) (l₁ i t)) ((x+y) t) ((x+y) (r₁ i t))) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [joint, Pi.add_apply]
    ring
  rw [hj]
  simp only [bare, k, deviation, middle, γ, parent, Pi.add_apply]
  ring

/-- Every enumerated parameter admits the same pair of centres for every
    path through its planar candidates. -/
theorem vertex (l r : ι → Equiv.Perm τ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hs : ∑ i ∈ I, c i = C)
    {p : InterlaceGeometry.Param} (hp : p ∈ InterlaceGeometry.parameters) :
    ∃ a b : ℝ, ∀ P : τ → InterlaceData.Point, (∀ t, P t ∈ InterlaceGeometry.candidates p) →
      energy I c l₀ r₀ (fun i => l i) (fun i => r i) (X ∘ P) (Y ∘ P)
        (deviation (X ∘ P) a) (deviation (Y ∘ P) b) ≤ Fintype.card τ * M := by
  obtain ⟨R,hr,_,hpts⟩ := InterlaceGeometry.all_points hp
  refine ⟨X R.center,Y R.center,?_⟩
  intro P hP
  rw [expansion]
  exact InterlaceRow.row I c l₀ r₀ l r hc hs hr P (fun t => hpts (P t) (hP t))

omit [Fintype τ] in
theorem blend_deviation (p : ℝ) (x y : τ → ℝ) (a b : ℝ) :
    deviation (blend p x y) (mix p a b) = blend p (deviation x a) (deviation y b) := by
  funext t
  unfold deviation blend mix
  ring

/-- Interpolate the entire cost with the common centres. This argument
    requires no convexity assumption on a single triple or on its slack. -/
theorem interpolate (psd₀ : ∀ z, 0 ≤ form univ I c l₀ r₀ z)
    (psd₁ : ∀ z, 0 ≤ form univ I c l₁ r₁ z)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y x' y' : τ → ℝ) (a b a' b' : ℝ)
    (hx : ∀ t, (0 ≤ x t ∧ 0 ≤ x' t) ∨ (x t ≤ 0 ∧ x' t ≤ 0))
    (hy : ∀ t, (0 ≤ y t ∧ 0 ≤ y' t) ∨ (y t ≤ 0 ∧ y' t ≤ 0))
    (h : energy I c l₀ r₀ l₁ r₁ x y (deviation x a) (deviation y b) ≤ Fintype.card τ * M)
    (h' : energy I c l₀ r₀ l₁ r₁ x' y' (deviation x' a') (deviation y' b') ≤ Fintype.card τ * M) :
    energy I c l₀ r₀ l₁ r₁ (blend p x x') (blend p y y')
      (deviation (blend p x x') (mix p a a')) (deviation (blend p y y') (mix p b b')) ≤
      Fintype.card τ * M := by
  rw [blend_deviation, blend_deviation]
  apply le_trans (convex I c l₀ r₀ l₁ r₁ psd₀ psd₁ hp hq x y _ _ x' y' _ _ hx hy)
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left h' hp]

end
end InterlaceConvex
