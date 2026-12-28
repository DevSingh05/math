import Interlace
import InterlaceWeights
import InterlaceData

open Finset Chords Interlace InterlaceWeights InterlaceData
namespace InterlaceRow
noncomputable section

def X (p : Point) : ℝ := p.1 / (10000000000 : ℝ)
def Y (p : Point) : ℝ := p.2 / (10000000000 : ℝ)
def H (R : Row) : ℝ := R.h / (10000000000 : ℝ)
def M : ℝ := 10777513/1000000
def C : ℝ := 7461/10000
def B : ℝ := 16*(41/5)
def γ : ℝ := (1-e)*B
def middle : ℝ := 4*(13/5)*r
def parent : ℝ := e*B
def scale : ℝ := 173184104575887500 * 10000000000^2

def cost (R : Row) (p : Point) : ℝ :=
  1 - |X p| - |Y p| + ((X p)^2 + (Y p)^2)/2 +
  (1/2 + 4*(13/5)) * ((X p-X R.center)^2 + (Y p-Y R.center)^2) +
  B * (X p+Y p-X R.center-Y R.center)^2

/-- The certificate uses a common integer scaling for the two sides. -/
theorem budget_eq (R : Row) (p : Point) :
    (budget R p : ℝ) =
      scale * slack (cost R) (X+Y) M γ C (H R) (H R+1/2) p := by
  unfold budget L scale slack cost γ B C M H e
  simp only [Pi.add_apply, X, Y, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10000000000)]
  push_cast
  ring

theorem charge_eq (p q u : Point) :
    (charge p q u : ℝ) = scale * (C * joint X Y middle parent p q u) := by
  unfold InterlaceData.charge scale C joint middle parent B e r gain X Y
  push_cast
  ring

theorem bounds {R : Row} (hr : R ∈ rows) {p : Point} (hp : p ∈ R.points) :
    H R ≤ X p + Y p ∧ X p + Y p ≤ H R + 1/2 := by
  obtain ⟨h₁,h₂⟩ := strip hr hp
  have h₃ : (R.h : ℝ) ≤ (p.1:ℝ)+p.2 := by exact_mod_cast h₁
  have h₄ : (p.1:ℝ)+p.2 ≤ (R.h:ℝ)+5000000000 := by exact_mod_cast h₂
  unfold H X Y
  constructor <;> linarith

theorem valid {R : Row} (hr : R ∈ rows) {p q u : Point}
    (hp : p ∈ R.points) (hq : q ∈ R.points) (hu : u ∈ R.points) :
    C * joint X Y middle parent p q u ≤
      (slack (cost R) (X+Y) M γ C (H R) (H R+1/2) p +
       2 * slack (cost R) (X+Y) M γ C (H R) (H R+1/2) q +
       slack (cost R) (X+Y) M γ C (H R) (H R+1/2) u)/4 := by
  have h : 4 * (charge p q u : ℝ) ≤
      (budget R p : ℝ) + 2 * (budget R q : ℝ) + (budget R u : ℝ) := by
    exact_mod_cast triple hr hp hq hu
  rw [charge_eq, budget_eq, budget_eq, budget_eq] at h
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : 0 < scale)
  linarith only [h]

/-- Row E on every path through one of the listed configurations. No
    hypothesis about the result of the finite triple test is required. -/
theorem row {ι τ : Type*} [Fintype τ] (I : Finset ι) (c : ι → ℝ)
    (l₀ r₀ : ι → τ → τ) (l₁ r₁ : ι → Equiv.Perm τ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hs : ∑ i ∈ I, c i = C)
    {R : Row} (hr : R ∈ rows) (P : τ → Point) (hp : ∀ t, P t ∈ R.points) :
    (∑ t, (cost R (P t) +
      γ * (∑ i ∈ I, c i * gain ((X+Y) (P (l₀ i t))) ((X+Y) (P t)) ((X+Y) (P (r₀ i t)))) +
      ∑ i ∈ I, c i * joint X Y middle parent (P (l₁ i t)) (P t) (P (r₁ i t)))) ≤
    Fintype.card τ * M := by
  exact path I c l₀ r₀ l₁ r₁ (cost R ∘ P) (X ∘ P) (Y ∘ P)
    M γ middle parent C (H R) (H R+1/2) (by norm_num [C]) (by norm_num [γ, B, e])
    hc hs (fun t => bounds hr (hp t)) (fun a b d => valid hr (hp a) (hp b) (hp d))

end
end InterlaceRow
