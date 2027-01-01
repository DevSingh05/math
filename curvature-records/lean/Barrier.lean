import Complete
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A causal barrier for the tail comparison

Use the metric of the retained packets as the first metric in the uniqueness
argument. Only this metric has to be close to the base on the scale of the
current width. The geometric inputs below are bounds on the base optical
covector in that metric, a bound for the displacement of the observer, and
the directed domain of dependence. Widths may be equal at successive indices.
-/
noncomputable section
open scoped InnerProductSpace
open Filter Topology Set Finset
namespace HorizonTrace.Barrier

/-- For the dual metric, U, M and T are the pairings of (du,du), (du,ds)
and (ds,ds). The conclusion gives both the causal sign and the time
orientation of du + K ε ds, including ε = 0. -/
theorem quadratic {U M T C c K ε : ℝ}
    (he : 0 ≤ ε) (hk : 0 ≤ K) (hc : 0 < c) (hK : C ≤ 2*K*c)
    (hu : U ≤ C*ε) (hm : M ≤ -c) (ht : T < 0) :
    U + 2*(K*ε)*M + (K*ε)^2*T ≤ 0 ∧ M + K*ε*T < 0 := by
  have h := mul_nonneg hk he
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hK he
    have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h)
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (K*ε)) ht.le
    linarith only [h₁,h₂,h₃,hu]
  · exact add_neg_of_neg_of_nonpos (hm.trans_lt (neg_neg_of_pos hc))
      (mul_nonpos_of_nonneg_of_nonpos h ht.le)

structure Tube where
  C : ℝ
  c : ℝ
  K : ℝ
  L : ℝ
  T : ℝ
  transverse : 0 < c
  tilt : 0 ≤ K
  choice : C ≤ 2*K*c
  motion : 0 ≤ L
  duration : 0 ≤ T

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a point of a future causal curve, choose an orthonormal frame in the
retained metric with ds = (s₀,0). The base du is (u₀,U) and the tangent is
(v₀,V). No optical function for the retained metric occurs. -/
structure Frame (E : Type*) [NormedAddCommGroup E] (b : Tube) (ε : ℝ) where
  u₀ : ℝ
  U : E
  s₀ : ℝ
  v₀ : ℝ
  V : E
  future : ‖V‖ ≤ v₀
  time : 0 < s₀
  mixed : -(u₀*s₀) ≤ -b.c
  error : ‖U‖^2-u₀^2 ≤ b.C*ε

variable {b : Tube} {ε : ℝ}

theorem pairing (p : Frame E b ε) (he : 0 ≤ ε) :
    0 ≤ p.u₀*p.v₀ + ⟪p.U,p.V⟫_ℝ + b.K*ε*(p.s₀*p.v₀) := by
  obtain ⟨hq,ho⟩ := quadratic he b.tilt b.transverse b.choice p.error p.mixed
    (neg_neg_of_pos (sq_pos_of_pos p.time))
  have hu : 0 < p.u₀ + b.K*ε*p.s₀ := by
    apply pos_of_mul_pos_left _ p.time.le
    linarith only [ho]
  have hn : ‖p.U‖ ≤ p.u₀ + b.K*ε*p.s₀ := by
    apply (sq_le_sq₀ (norm_nonneg _) hu.le).mp
    linarith only [hq]
  have hm := mul_le_mul hn p.future (norm_nonneg _) hu.le
  linarith only [hm,neg_le_of_abs_le (abs_real_inner_le_norm p.U p.V)]

/-- The two scalar coordinate functions along a causal segment from a
slice foot to the retained observer. The endpoint bound includes the
observer displacement in the fixed base chart. -/
structure Segment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Tube) (ε foot depth : ℝ) where
  u : ℝ → ℝ
  s : ℝ → ℝ
  cont_u : ContinuousOn u (Icc 0 1)
  cont_s : ContinuousOn s (Icc 0 1)
  start_u : u 0 = foot
  start_s : s 0 = 0
  stop_u : u 1 ≤ depth + b.L*ε
  stop_s : s 1 ≤ b.T
  frame : ∀ t ∈ interior (Icc (0:ℝ) 1), ∃ p : Frame E b ε,
    HasDerivAt u (p.u₀*p.v₀ + ⟪p.U,p.V⟫_ℝ) t ∧ HasDerivAt s (p.s₀*p.v₀) t

variable {foot stop : ℝ}

theorem monotone (a : Segment E b ε foot stop) (he : 0 ≤ ε) :
    MonotoneOn (fun t => a.u t + b.K*ε*a.s t) (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (a.cont_u.add (continuousOn_const.mul a.cont_s))
  · intro t ht
    obtain ⟨p,hu,hs⟩ := a.frame t ht
    exact (hu.add (hs.const_mul (b.K*ε))).differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨p,hu,hs⟩ := a.frame t ht
    exact (pairing p he).trans_eq (hu.add (hs.const_mul (b.K*ε))).deriv.symm

theorem foot_bound (a : Segment E b ε foot stop) (he : 0 ≤ ε) :
    foot ≤ stop + (b.L + b.K*b.T)*ε := by
  have h := monotone a he (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [a.start_u,a.start_s,mul_zero,add_zero] at h
  have ht := mul_le_mul_of_nonneg_left a.stop_s (mul_nonneg b.tilt he)
  linarith only [h,ht,a.stop_u]

/-- With d the sampled base depth, the j-th raw band has lower edge at
least d j - B * w j. The cutoff for the n-th tail is d n + A * w n. -/
structure Schedule where
  t : ℕ → ℝ
  w : ℕ → ℝ
  d : ℕ → ℝ
  η : ℝ
  m : ℝ
  A : ℝ
  B : ℝ
  decreasing : StrictAnti t
  positive : ∀ n, 0 < w n
  small : ∀ n, w n ≤ 1
  ordered : Antitone w
  gap : ∀ j, w j ≤ η*(t j - t (j+1))
  speed : 0 < m
  slope : ∀ j i, j ≤ i → m*(t j-t i) ≤ d j-d i
  upper : 0 < A
  lower : 0 ≤ B
  slack : (A+B)*η < m

namespace Schedule
variable (S : Schedule)

def level (n : ℕ) := S.d n + S.A*S.w n

theorem depth_anti : Antitone S.d := by
  intro j i hji
  exact sub_nonneg.mp ((mul_nonneg S.speed.le
    (sub_nonneg.mpr (S.decreasing.antitone hji))).trans (S.slope j i hji))

theorem strict {j n : ℕ} (hj : j < n) : S.level n < S.d j - S.B*S.w j := by
  have h₁ := mul_le_mul_of_nonneg_left (S.ordered hj.le) S.upper.le
  have h₂ := mul_le_mul_of_nonneg_left (S.gap j) (add_nonneg S.upper.le S.lower)
  have h₃ := mul_lt_mul_of_pos_right S.slack
    (sub_pos.mpr (S.decreasing (Nat.lt_succ_self j)))
  have h₄ := mul_le_mul_of_nonneg_left
    (S.decreasing.antitone (show j+1 ≤ n from hj)) S.speed.le
  unfold level
  linarith only [h₁,h₂,h₃,h₄,S.slope j n hj.le]

theorem safe {n i : ℕ} (hni : n ≤ i) {P r : ℝ} {e : ℕ}
    (he : 0 ≤ ε) (ha : 1 ≤ e) (hp : 0 ≤ P) (hr : 0 ≤ r)
    (hb : (b.L+b.K*b.T)*P*r < S.A) (hc : ε ≤ P*S.w n^e*r)
    (a : Segment E b ε foot (S.d i)) : foot < S.level n := by
  have hpos := S.positive n
  have h₁ : S.w n ^ e ≤ S.w n := by
    simpa using pow_le_pow_of_le_one hpos.le (S.small n) ha
  have h₂ := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp) hr)
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (add_nonneg b.motion (mul_nonneg b.tilt b.duration))
  have h₄ := mul_lt_mul_of_pos_right hb hpos
  unfold level
  linarith only [foot_bound a he,S.depth_anti hni,h₃,h₄]
end Schedule

/-- The low norm p is taken before correction. The square estimate encodes
disjointness, and the column estimate encodes vertical integration inside
a single raw band. In the application p is the level 12 norm, e = a - 12. -/
structure Packets (V Y W : Type*) [NormedAddCommGroup V] [AddCommMonoid W]
    (S : Schedule) where
  z : Y → ℝ
  H : ℕ → V → Y → W
  raw : Record V → Y → W
  p : (Y → W) → ℝ
  P : ℝ
  e : ℕ
  order : 1 ≤ e
  coeff : 0 ≤ P
  nonneg : ∀ f, 0 ≤ p f
  zero : ∀ j y, H j 0 y = 0
  support : ∀ j v y, z y < S.d j - S.B*S.w j → H j v y = 0
  synthesis : ∀ (x : Record V) l, (∀ j ≥ l, x j = 0) →
    ∀ y, raw x y = ∑ j ∈ range l, H j (x j) y
  disjoint : ∀ (x : Record V) l, (∀ j ≥ l, x j = 0) →
    p (raw x)^2 ≤ ∑ j ∈ range l, p (H j (x j))^2
  column : ∀ j v, p (H j v) ≤ P*S.w j^e*‖v‖

variable {V Y W : Type*} [NormedAddCommGroup V] [AddCommMonoid W]
  {S : Schedule} {x : Record V}
namespace Packets
variable (H : Packets V Y W S)

theorem matching (n : ℕ) (hx : Short x) {y : Y} (hy : H.z y < S.level n) :
    H.raw x y = H.raw (tail n x) y := by
  obtain ⟨l,hl⟩ := hx
  have hl' (j : ℕ) (hj : j ≥ l) : tail n x j = 0 := by simp [tail_apply,hl j hj]
  rw [H.synthesis x l hl,H.synthesis _ l hl']
  apply sum_congr rfl
  intro j _
  rw [tail_apply]
  split
  · next hj => rw [H.support j _ y (hy.trans (S.strict hj)),H.zero]
  · rfl

theorem low (n : ℕ) (hx : Short x) :
    H.p (H.raw (tail n x)) ≤ H.P*S.w n^H.e*‖tail n x‖ := by
  obtain ⟨l,hl⟩ := tail_short n hx
  have hp := H.coeff
  have hw := S.positive n
  apply (sq_le_sq₀ (H.nonneg _) (by positivity)).mp
  apply (H.disjoint _ l hl).trans
  have each (j : ℕ) :
      H.p (H.H j (tail n x j)) ≤ H.P*S.w n^H.e*‖tail n x j‖ := by
    apply (H.column j _).trans
    by_cases hj : j < n
    · simp [tail_apply,hj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (S.positive j).le (S.ordered (le_of_not_gt hj)) _) hp
  calc
    _ ≤ ∑ j ∈ range l, (H.P*S.w n^H.e)^2 * ‖tail n x j‖^2 := by
      apply sum_le_sum
      intro j _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (H.nonneg _) (each j) _
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow (H.P*S.w n^H.e)]
      exact mul_le_mul_of_nonneg_left (sum_bound _ _) (sq_nonneg _)
end Packets

/-- Geometric hypotheses on finite controls. The dependence set includes
the feet of the full past of the observer through sample i. In the
uniqueness hypothesis it is computed in the FIRST solution alone. The
reading is x + F x, with rotations fixed at the original base. -/
structure Domain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Tube) (H : Packets V Y W S) (F : Record V → Record V) (r : ℝ) where
  feet : (Y → W) → ℕ → Set Y
  radius : 0 ≤ r
  margin : (b.L+b.K*b.T)*H.P*r < S.A
  paths : ∀ x, Short x → ‖x‖ ≤ r → ∀ i, ∀ y ∈ feet (H.raw x) i,
    Nonempty (Segment E b (H.p (H.raw x)) (H.z y) (S.d i))
  unique : ∀ x z, Short x → Short z → ‖x‖ ≤ r → ‖z‖ ≤ r → ∀ i D,
    (∀ y ∈ feet (H.raw x) i, H.z y < D) →
    (∀ y, H.z y < D → H.raw x y = H.raw z y) →
    (x + F x) i = (z + F z) i

namespace Domain
variable {H : Packets V Y W S} {F : Record V → Record V} {r : ℝ}
  (D : Domain E b H F r)
include D

theorem confined (n : ℕ) (hs : Short x) (hx : ‖x‖ ≤ r) {i : ℕ} (hi : n ≤ i) :
    ∀ y ∈ D.feet (H.raw (tail n x)) i, H.z y < S.level n := by
  intro y hy
  have ht := (tail_bound n x).trans hx
  obtain ⟨a⟩ := D.paths _ (tail_short n hs) ht i y hy
  have hc := (H.low n hs).trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg H.coeff (pow_pos (S.positive n) _).le))
  exact S.safe hi (H.nonneg _) H.order H.coeff D.radius D.margin hc a

theorem reading (n : ℕ) (hs : Short x) (hx : ‖x‖ ≤ r) {i : ℕ} (hi : n ≤ i) :
    (x + F x) i = (tail n x + F (tail n x)) i := by
  apply Eq.symm
  apply D.unique _ _ (tail_short n hs) hs ((tail_bound n x).trans hx) hx i (S.level n)
  · exact D.confined n hs hx hi
  · exact fun _ hy => (H.matching n hs hy).symm

/-- Pointwise version matching the depth condition in the operator test. -/
theorem depth : ∀ n x, Short x → ‖x‖ ≤ r → ∀ i ≥ n, F x i = F (tail n x) i := by
  intro n x hs hx i hi
  have h := D.reading n hs hx hi
  simp only [lp.coeFn_add,Pi.add_apply,tail_apply,ite_eq_right (not_lt.mpr hi)] at h
  exact add_left_cancel h

theorem triangular : ∀ n x, Short x → ‖x‖ ≤ r →
    tail n (F x) = tail n (F (tail n x)) := by
  intro n x hs hx
  apply lp.ext
  funext i
  rw [tail_apply,tail_apply]
  split
  · rfl
  · next h => exact D.depth n x hs hx i (le_of_not_gt h)

/-- No nonlinear wave equation on a nonsmooth input is required. Only the
coefficient map is completed. Its full reading preserves exact tails. -/
theorem completion [CompleteSpace V] (h₀ : F 0 = 0)
    (hlip : ∀ x y, Short x → Short y → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖F x - F y‖ ≤ 1/2 * ‖x-y‖) :
    ∃ G : Record V → Record V, Weyl.Tail.Control tail G r ∧
      (∀ x, ‖x‖ ≤ r → Tendsto (fun l => cut l x + F (cut l x)) atTop (𝓝 (x + G x))) ∧
      (∀ n x, ‖x‖ ≤ r →
        tail n (x + G x) = tail n (tail n x + G (tail n x))) ∧
      ∀ n x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        (tail n (x + G x) = tail n (y + G y) ↔ tail n x = tail n y) := by
  have h : FiniteData F r := ⟨D.radius,h₀,hlip,D.triangular⟩
  obtain ⟨G,hG,hlim⟩ := h.extension
  refine ⟨G,hG,fun x hx => (cut_converges x).add (hlim x hx),?_,?_⟩
  · intro n x hx
    have hnn : tail n (tail n x) = tail n x := by
      apply lp.ext
      funext i
      rw [tail_apply,tail_apply]
      split <;> rfl
    rw [map_add,map_add,hnn,hG.triangular n x (mem_closedBall_zero_iff.mpr hx)]
  · exact fun n x y hx hy => Weyl.Tail.same_tail hG n
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
end Domain

#print axioms quadratic
#print axioms pairing
#print axioms monotone
#print axioms foot_bound
#print axioms Schedule.depth_anti
#print axioms Schedule.strict
#print axioms Schedule.safe
#print axioms Packets.matching
#print axioms Packets.low
#print axioms Domain.confined
#print axioms Domain.reading
#print axioms Domain.depth
#print axioms Domain.triangular
#print axioms Domain.completion
end HorizonTrace.Barrier
