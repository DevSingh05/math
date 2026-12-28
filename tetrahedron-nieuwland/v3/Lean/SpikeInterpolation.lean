import SpikeBounds

noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Func := ℝ → ℝ → ℝ
def quadratic (f : ℝ → ℝ) := ∃ a b c : ℝ, ∀ t : ℝ, f t = a+b*t+c*t^2
def biquadratic (f : Func) :=
  (∀ x, quadratic (f x)) ∧ (∀ y, quadratic (fun x => f x y))

def lag (x a b c : ℝ) := mix x (2*a) (4*b-a-c) (2*c)

theorem interpolate (f : ℝ → ℝ) (h : quadratic f) (t : ℝ) :
    lag t (f 0) (f (1/2)) (f 1) = 2*f t := by
  obtain ⟨a,b,c,hf⟩ := h
  simp only [hf,lag,mix]
  ring

def matchesAt (m : ℝ) (v : Tri Cub) (f : ℝ → ℝ) :=
  Cub.value m v.x = f 0 ∧ Cub.value m v.y = f (1/2) ∧ Cub.value m v.z = f 1

def represents (m : ℝ) (g : Net Cub) (f : Func) :=
  biquadratic f ∧ matchesAt m g.x (f 0) ∧ matchesAt m g.y (f (1/2)) ∧ matchesAt m g.z (f 1)

theorem represents_of_int (m : ℝ) (t : Pattern) (j : Tri Cub → Cub) (f : Func)
    (q : biquadratic f)
    (r : ∀ a b : Int, Cub.value m (j (invariants t a b)) = f (a/2) (b/2)) :
    represents m (sample t j) f := by
  refine ⟨q,?_⟩
  simp only [matchesAt,sample,rowOf,r]
  norm_num

theorem readrow (m : ℝ) (r : Tri Cub) (f : ℝ → ℝ)
    (hf : quadratic f) (h : matchesAt m r f) (u : ℝ) :
    ve m (bern r) u = 2*f u := by
  rw [← interpolate f hf u]
  simp only [ve,bern,lag,Cub.value_sc,Cub.value_sub,h.1,h.2.1,h.2.2,Int.cast_ofNat]

theorem pass (m : ℝ) (g : Net Cub) (x y : ℝ) :
    gev m (prepare g) x y =
      lag x (ve m (bern g.x) y) (ve m (bern g.y) y) (ve m (bern g.z) y) := by
  unfold prepare
  rw [refocus]
  simp only [ve,turn,bern,lag,mix,Cub.value_sc,Cub.value_sub,Int.cast_ofNat]
  ring

theorem grid_value {m : ℝ} (g : Net Cub) (f : Func) (h : represents m g f) (x y : ℝ) :
    gev m (prepare g) x y = 4*f x y := by
  rcases h with ⟨⟨hf,hf'⟩,h1,h2,h3⟩
  rw [pass,readrow _ _ _ (hf _) h1,readrow _ _ _ (hf _) h2,readrow _ _ _ (hf _) h3]
  have h := interpolate _ (hf' y) x
  simp only [lag,mix] at h ⊢
  linarith only [h]

theorem signs_of_nine {m : ℝ} (r : Root m)
    (t : Pattern) (ht : t ∈ regularList ++ splitList) (f g h : Func)
    (hf : represents m (sample t Tri.x) f)
    (hg : represents m (sample t Tri.y) g)
    (hh : represents m (sample t Tri.z) h)
    (x y : ℝ) (hx : unit x) (hy : unit y) :
    0 ≤ h x y ∨ 0 ≤ f x y ∧ 0 ≤ g x y := by
  have s := all_signs r t ht x y hx hy
  change criterion (gev m (prepare (sample t Tri.x)) x y)
    (gev m (prepare (sample t Tri.y)) x y)
    (gev m (prepare (sample t Tri.z)) x y) at s
  rw [grid_value _ _ hf, grid_value _ _ hg, grid_value _ _ hh] at s
  rcases s with s | ⟨ha,hb⟩
  · left; linarith
  · right; constructor <;> linarith

#print axioms signs_of_nine
end Tetra.Spike
