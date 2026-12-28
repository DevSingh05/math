import TiltBounds

/-! An affine self-map factoring through the oblique projection. -/
noncomputable section
namespace Five.Tilt
open Tetra Tetra.Expansion FourVertex Metric Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

def raw (a b m γ L H : ℝ) (w : Space) : End3 :=
  keep m γ L H • LinearMap.id +
    step m γ H • (longitudinal a b γ).smulRight w

def cap (a b m γ L H : ℝ) (w : Space) : End3 :=
  let f := raw a b m γ L H w
  f - (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).toLinearMap.smulRight (f (G a b))

def offset (a b m γ L H : ℝ) (w z c : Space) : Space :=
  moved m γ L H • z - (step m γ H * longitudinal a b γ z) • w + tip m • c

variable {P : Solid} {A : Finset Vertex} {c w z : Space} {a b m e γ L H : ℝ}

lemma raw_apply (a b m γ L H : ℝ) (w v : Space) :
    raw a b m γ L H w v =
      keep m γ L H • v + (step m γ H * longitudinal a b γ v) • w := by
  simp [raw,smul_smul]

lemma at_G (a b m γ L H : ℝ) (w : Space) :
    cap a b m γ L H w (G a b) = 0 := by
  change raw a b m γ L H w (G a b) - (1:ℝ) • raw a b m γ L H w (G a b) = _
  rw [one_smul,sub_self]

lemma cap_apply (a b m γ L H : ℝ) (w v : Space) :
    cap a b m γ L H w v = raw a b m γ L H w v - v 2 • raw a b m γ L H w (G a b) := rfl

lemma at_axis (a b m γ L H : ℝ) (w v : Space) :
    cap a b m γ L H w v =
      raw a b m γ L H w (v - v 2 • G a b) := by rw [map_sub,map_smul,cap_apply]

lemma raw_G (r : Regular P A c a b m e) (p : Chord P A a b m γ w z L H) :
    ‖raw a b m γ L H w (G a b)‖ ≤ 10^8 := by
  have s := scale r p
  have x : ‖G a b‖ ≤ 4*10^7 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [ng];linarith only [r.small]
  have j := norm_nonneg (G a b)
  have nm : 0 ≤ norm2 a b := by unfold norm2; positivity
  have q : ⟪Y a b,G a b⟫ = norm2 a b := by simp only [Y,G,Five.triple,norm2];ring
  have t := s.positive
  rw [raw_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg s.cap,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos t,
    along,axis,q,zero_sub,abs_neg,abs_mul,p.tilt,abs_of_nonneg nm,←mul_assoc]
  have v := mul_le_of_le_one_left j s.unit
  linarith only [x,v,mul_le_mul s.factor p.size (norm_nonneg _) (by norm_num)]

lemma compensate (r : Regular P A c a b m e) (p : Chord P A a b m γ w z L H)
    {i : Vertex} (hi : i ∈ A) :
    c + (-(P i 2)/tip m) • raw a b m γ L H w (G a b) ∈ hull P := by
  apply r.ball
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_pos (tip_pos r),div_mul_eq_mul_div,div_le_iff₀ (tip_pos r)]
  have k := r.close i hi
  linarith only [mul_le_mul k (raw_G r p) (norm_nonneg _) ((abs_nonneg _).trans k),
    r.eps]

lemma hull3 {u v z c : Space} {d f t q : ℝ} (U : u ∈ hull P) (V : v ∈ hull P)
    (Z : z ∈ hull P) (C : c ∈ hull P) (pd : 0 ≤ d) (pf : 0 ≤ f)
    (pt : f ≤ t) (pq : 0 ≤ q) (eq : d+t+q=1) :
    d • u + f • (v-z) + (t • z + q • c) ∈ hull P := by
  let a : Tetra.I → ℝ := ![d,f,t-f,q]
  let b : Tetra.I → Space := ![u,v,z,c]
  have ha : ∀ i ∈ Finset.univ, 0 ≤ a i := by
    intro i _;fin_cases i <;> norm_num [a] <;> linarith
  have hb : ∀ i ∈ Finset.univ, b i ∈ hull P := by
    intro i _;fin_cases i
    · exact U
    · exact V
    · exact Z
    · exact C
  have total : ∑ i, a i=1 := by simp [a,Fin.sum_univ_four]; linarith
  have k := (convex_convexHull ℝ (Set.range P)).sum_mem ha total hb
  rw [Fin.sum_univ_four] at k
  convert k using 1 <;> try rfl
  change _ = d • u + f • v + (t-f) • z + q • c
  rw [smul_sub,sub_smul]
  abel

theorem on_active (r : Regular P A c a b m e) (p : Chord P A a b m γ w z L H)
    {i : Vertex} (hi : i ∈ A) :
    cap a b m γ L H w (P i) + offset a b m γ L H w z c ∈ hull P := by
  have s := scale r p
  have eq : keep m γ L H + moved m γ L H + tip m = 1 := by unfold keep;ring
  have d := p.projection i hi
  have t := s.positive.le
  have q := hull3 (base_member P i) p.high p.low (compensate r p hi)
    s.cap (mul_nonneg t d.1) (mul_le_mul_of_nonneg_left d.2 t) (tip_pos r).le eq
  rw [add_sub_cancel_left,smul_add (tip m),smul_smul,mul_div_cancel₀ _ (tip_pos r).ne',
      neg_smul,map_sub,mul_sub,sub_smul] at q
  rw [cap_apply,raw_apply,offset,moved,length]
  convert q using 1
  abel

theorem on_all (r : Regular P A c a b m e) (p : Chord P A a b m γ w z L H)
    (i : Vertex) :
    cap a b m γ L H w (P i) + offset a b m γ L H w z c ∈ hull P := by
  by_contra ne
  obtain ⟨l,t,u,h⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range P)) ((Set.finite_range P).isCompact_convexHull ℝ).isClosed ne
  let R := cap a b m γ L H w
  let y := offset a b m γ L H w z c
  have g : (l.toLinearMap.comp R) (G a b) = 0 := by
    change l (R _) = _
    rw [show R = _ from rfl,at_G,map_zero]
  have bound : ∀ j ∈ A, (l.toLinearMap.comp R) (P j) ≤ t - l y := by
    intro j hj
    have e : l (R (P j)+y) < t := u _ (on_active r p hj)
    rw [map_add] at e
    exact le_sub_iff_add_le.mpr e.le
  have f : l (R (P i)) ≤ t-l y := vanish r _ g bound _ (base_member P i)
  change t < l (R (P i)+y) at h
  rw [map_add] at h
  linarith only [h,f]
#print axioms on_all
end Five.Tilt
