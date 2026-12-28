import PackRange

/-! Rational interval tests for discarding a block or using a common
relabeling in the local test. Squaring takes the distance of the
coordinate interval to zero for the lower bound. -/
namespace Five.Box7.Pack
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def mag (a : Span) : Span := ⟨max 0 (max a.lo (-a.hi)),max (-a.lo) a.hi⟩

theorem Has.mag {a : Span} {x : ℚ} (h : Has a x) : Has (mag a) |x| := by
  refine ⟨max_le (abs_nonneg x) (max_le (h.1.trans (le_abs_self x))
    ((neg_le_neg h.2).trans (neg_le_abs x))),abs_le.mpr ⟨?_,le_max_of_le_right h.2⟩⟩
  exact neg_le.mp (le_max_of_le_left (neg_le_neg h.1))

def squared (a : Span) : Span := ⟨(mag a).lo^2,(mag a).hi^2⟩

theorem Has.squared {a : Span} {x : ℚ} (h : Has a x) : Has (squared a) (x^2) := by
  rw [←sq_abs]
  exact ⟨pow_le_pow_left₀ (le_max_left 0 _) h.mag.1 2,
    pow_le_pow_left₀ (abs_nonneg _) h.mag.2 2⟩

def distance2 (n : ℕ) (B : Box) (i j : Vertex) : Span :=
  let u := fun k => squared (minus (point n B i k) (point n B j k))
  plus (plus (u 0) (u 1)) (u 2)

variable {n : ℕ} {B : Box} {q : Node} {σ : Equiv.Perm Vertex}

theorem distance2_has (n : ℕ) (h : InBox q B) (i j : Vertex) :
    Has (distance2 n B i j) (RatLocal.d2 n q i j) := by
  change Has _ (∑ k, (gridQ n q i k - gridQ n q j k)^2)
  rw [Fin.sum_univ_three]
  have u := fun k => ((point_has n h i k).minus (point_has n h j k)).squared
  exact ((u 0).plus (u 1)).plus (u 2)

def skip (n : ℕ) (B : Box) : Prop :=
  (B.hi 1:ℚ)/n + 87/100*(1/n) < 1/260 ∨
  (∀ i, (mag (point n B i 2)).hi + 87/100*(1/n) < 1/530) ∨
  (∃ i j : Vertex, i < j ∧ (1+174/100*(1/(n:ℚ)))^2 < (distance2 n B i j).lo)

instance (n : ℕ) (B : Box) : Decidable (skip n B) := by
  unfold skip
  infer_instance

theorem skip_sound (h : InBox q B) (k : skip n B) : ¬screenQ n q := by
  rintro ⟨s,⟨i,t⟩,u⟩
  rcases k with k|k|⟨a,b,_,k⟩
  · have l : (q 1:ℚ)/n ≤ (B.hi 1:ℚ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (h 1).2) (by positivity)
    exact k.not_ge (s.trans (add_le_add l le_rfl))
  · exact (k i).not_ge (t.trans (add_le_add (point_has n h i 2).mag.2 le_rfl))
  · exact k.not_ge ((distance2_has n h a b).1.trans (u a b))

def edgeFits (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℚ) : Prop :=
  let d := distance2 n B (σ i) (σ j)
  (-0.00197:ℚ) < 12*RatLocal.tau^2*d.lo-y ∧ 12*RatLocal.tau^2*d.hi-y < 0.00197

instance (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℚ) :
    Decidable (edgeFits n B σ i j y) := by
  unfold edgeFits
  infer_instance

theorem edgeFits_sound (h : InBox q B) {i j : Vertex} {y : ℚ} (k : edgeFits n B σ i j y) :
    RatLocal.near n q σ i j y := by
  have d := distance2_has n h (σ i) (σ j)
  rw [RatLocal.near,abs_lt]
  exact ⟨k.1.trans_le (sub_le_sub
    (mul_le_mul_of_nonneg_left d.1 (by positivity)) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_left d.2 (by positivity)) le_rfl).trans_lt k.2⟩

def near (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) : Prop :=
  edgeFits n B σ 1 0 18 ∧ edgeFits n B σ 2 0 18 ∧ edgeFits n B σ 2 1 18 ∧
    (∀ i : Fin 3, edgeFits n B σ 3 i.castSucc.castSucc (6+3*RatLocal.tau^2)) ∧
    (∀ i : Fin 3, edgeFits n B σ 4 i.castSucc.castSucc (6+3*RatLocal.tau^2))

instance (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) : Decidable (near n B σ) := by
  unfold near
  infer_instance

theorem near_sound (h : InBox q B) (k : near n B σ) : localQ n q := by
  obtain ⟨a,b,c,d,e⟩ := k
  exact ⟨σ,edgeFits_sound h a,edgeFits_sound h b,edgeFits_sound h c,
    fun i => edgeFits_sound h (d i),fun i => edgeFits_sound h (e i)⟩
#print axioms skip_sound
#print axioms near_sound
end Five.Box7.Pack
