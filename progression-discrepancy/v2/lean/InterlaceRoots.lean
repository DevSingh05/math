import InterlaceRow

open Finset Chords Interlace InterlaceWeights InterlaceData
namespace InterlaceRoots
open InterlaceRow (X Y H C)

/-- Candidate centres for rows C and D, respectively, scaled by 10¹⁰. -/
def centers : List (Point × Point) :=
[
  ((0, 0), (0, 0)),
  ((1509695291, 1509695291), (1470588235, 1470588235)),
  ((2875109861, 2875109861), (2786326824, 2786326824)),
  ((4016889086, 4016889086), (4132638118, 4132638118)),
  ((5382303657, 5382303657), (5448376706, 5448376706)),
  ((7071070000, 7071070000), (7071070000, 7071070000)),
  ((2730038438, 839292188), (2649524132, 758777882)),
  ((5417272257, 3247579876), (5485505132, 3315812751)),
  ((1256430550, -3029283736), (1201680672, -3084033613)),
  ((3943664369, -620996048), (4037661672, -526998745)),
  ((0, -7071070000), (0, -7071070000)),
  ((1291399151, -5164007516), (1238809098, -5216597569)),
  ((2656813721, -3798592946), (2554547686, -3900858980)),
  ((3798592946, -2656813721), (3900858980, -2554547686)),
  ((5164007516, -1291399151), (5216597569, -1238809098)),
  ((7071070000, 0), (7071070000, 0)),
  ((839292188, 2730038438), (758777882, 2649524132)),
  ((3247579876, 5417272257), (3315812751, 5485505132)),
  ((775354681, 775354681), (690891294, 690891294)),
  ((1464465000, 1464465000), (1464465000, 1464465000)),
  ((3282548476, 3282548476), (3352941176, 3352941176)),
  ((684933555, -1988980612), (594885333, -2079028833)),
  ((1988980612, -684933555), (2079028833, -594885333)),
  ((620996048, -3943664369), (526998745, -4037661672)),
  ((3029283736, -1256430550), (3084033613, -1201680672)),
  ((-3029283736, 1256430550), (-3084033613, 1201680672)),
  ((-620996048, 3943664369), (-526998745, 4037661672)),
  ((-1988980612, 684933555), (-2079028833, 594885333)),
  ((-684933555, 1988980612), (-594885333, 2079028833)),
  ((-3282548476, -3282548476), (-3352941176, -3352941176)),
  ((-1464465000, -1464465000), (-1464465000, -1464465000)),
  ((-775354681, -775354681), (-690891294, -690891294)),
  ((-3247579876, -5417272257), (-3315812751, -5485505132)),
  ((-839292188, -2730038438), (-758777882, -2649524132)),
  ((-7071070000, 0), (-7071070000, 0)),
  ((-5164007516, 1291399151), (-5216597569, 1238809098)),
  ((-3798592946, 2656813721), (-3900858980, 2554547686)),
  ((-2656813721, 3798592946), (-2554547686, 3900858980)),
  ((-1291399151, 5164007516), (-1238809098, 5216597569)),
  ((0, 7071070000), (0, 7071070000)),
  ((-3943664369, 620996048), (-4037661672, 526998745)),
  ((-1256430550, 3029283736), (-1201680672, 3084033613)),
  ((-5417272257, -3247579876), (-5485505132, -3315812751)),
  ((-2730038438, -839292188), (-2649524132, -758777882)),
  ((-7071070000, -7071070000), (-7071070000, -7071070000)),
  ((-5382303657, -5382303657), (-5448376706, -5448376706)),
  ((-4016889086, -4016889086), (-4132638118, -4132638118)),
  ((-2875109861, -2875109861), (-2786326824, -2786326824)),
  ((-1509695291, -1509695291), (-1470588235, -1470588235)),
  ((0, 0), (0, 0))]

/-- The flag d selects row D when true and row C when false. -/
def residual (d : Bool) (R : Row) (z p : Point) : ℤ :=
  17617910 * ((if d then 265619500000000000000 else 248727600000000000000) +
    10000000000 * ((p.1.natAbs : ℤ) + (p.2.natAbs : ℤ))) -
  8808955 * (p.1^2 + p.2^2) -
  184988055 * ((p.1-z.1)^2 + (p.2-z.2)^2) -
  (if d then 281886560 else 225509248) * (p.1+p.2-z.1-z.2)^2 -
  121345704 * (p.1+p.2-R.h) * (R.h+5000000000-p.1-p.2)

def passes (R : Row) (z : Point × Point) : Bool :=
  R.points.all fun p =>
    decide (0 ≤ residual false R z.1 p ∧ 0 ≤ residual true R z.2 p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem checked : (rows.all fun R => centers.any (passes R)) = true := by
  decide +kernel

noncomputable section
def B (d : Bool) : ℝ := if d then 16 else 16*(4/5)
def γ (d : Bool) : ℝ := (if d then w else s)*B d
def M (d : Bool) : ℝ := if d then 731239/200000 else 871819/250000
def scale : ℝ := 17617910 * 10000000000^2

def cost (d : Bool) (z p : Point) : ℝ :=
  1 - |X p| - |Y p| + ((X p)^2 + (Y p)^2)/2 +
  (1/2 + 4*(5/2)) * ((X p-X z)^2 + (Y p-Y z)^2) +
  B d * (X p+Y p-X z-Y z)^2

set_option maxHeartbeats 1000000 in
theorem residual_eq (d : Bool) (R : Row) (z p : Point) :
    (residual d R z p : ℝ) =
      scale * slack (cost d z) (X+Y) (M d) (γ d) C (H R) (H R+1/2) p := by
  cases d <;>
    simp only [residual, scale, slack, cost, γ, B, C, M, H, w, s, Pi.add_apply, X, Y,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10000000000), Bool.false_eq_true,
      if_false, if_true] <;>
    push_cast <;> ring

theorem center (d : Bool) {R : Row} (hr : R ∈ rows) :
    ∃ z : Point, ∀ p ∈ R.points, 0 ≤
      slack (cost d z) (X+Y) (M d) (γ d) C (H R) (H R+1/2) p := by
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked R hr)
  unfold passes at hz
  refine ⟨if d then z.2 else z.1, ?_⟩
  intro p hp
  have h := of_decide_eq_true (List.all_eq_true.mp hz p hp)
  have hn : 0 ≤ residual d R (if d then z.2 else z.1) p := by
    cases d
    · exact h.1
    · exact h.2
  have ht : 0 ≤ (residual d R (if d then z.2 else z.1) p : ℝ) := by exact_mod_cast hn
  rw [residual_eq] at ht
  exact nonneg_of_mul_nonneg_right ht (by unfold scale; positivity)

/-- One centre works for all paths through the configuration and all
    choices of the ordinary clock. -/
theorem row {ι τ : Type*} (d : Bool) {R : Row} (hr : R ∈ rows) :
    ∃ z : Point, ∀ (I : Finset ι) (c : ι → ℝ) (l r : ι → τ → τ),
    (∀ i ∈ I, 0 ≤ c i) → (∑ i ∈ I, c i = C) →
    ∀ P : τ → Point, (∀ t, P t ∈ R.points) →
    ∀ t, cost d z (P t) + γ d * (∑ i ∈ I,
      c i * gain ((X+Y) (P (l i t))) ((X+Y) (P t)) ((X+Y) (P (r i t)))) ≤ M d := by
  obtain ⟨z,hz⟩ := center d hr
  refine ⟨z, ?_⟩
  intro I c l r hc hs P hp t
  have h := hz (P t) (hp t)
  unfold slack at h
  have hn : 0 ≤ γ d := by cases d <;> norm_num [γ, B, s, w]
  have ho := ordinary I c l r ((X+Y) ∘ P) hn hc hs
    (fun a => InterlaceRow.bounds hr (hp a)) t
  simp only [Function.comp_apply] at ho
  linarith only [h, ho]

end
end InterlaceRoots
