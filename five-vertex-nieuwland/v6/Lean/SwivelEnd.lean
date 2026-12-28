import SwivelBounds

/-! An affine self-map factoring through the oblique projection. -/
noncomputable section
namespace Five.Swivel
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

variable {P : Solid} {A : Finset Vertex} {c w z : Space} {a b m γ L H : ℝ}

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

theorem on_active (r : Regular P A c a b m) (p : Chord P A a b m γ w z L H)
    {i : Vertex} (hi : i ∈ A) :
    cap a b m γ L H w (P i) + offset a b m γ L H w z c ∈ hull P := by
  have s := scale r p
  have eq : keep m γ L H + moved m γ L H + tip m = 1 := by unfold keep;ring
  have d := p.projection i hi
  have t := s.positive.le
  obtain ⟨δ,dp,f⟩ := r.ball
  have dc : c ∈ hull P := f (mem_closedBall_self dp.le)
  have q := hull3 (base_member P i) p.high p.low dc
    s.cap (mul_nonneg t d.1) (mul_le_mul_of_nonneg_left d.2 t) (tip_pos r).le eq
  rw [add_sub_cancel_left,map_sub,mul_sub,sub_smul] at q
  rw [cap_apply,r.close i hi,zero_smul,sub_zero,raw_apply,offset,moved,length]
  convert q using 1
  abel

theorem on_all (r : Regular P A c a b m) (p : Chord P A a b m γ w z L H)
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
end Five.Swivel
