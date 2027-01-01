import Passage13

/-! A finite exact upper certificate for a family of planar similarities.
Each ray specifies a linear inequality in the two rotation coordinates. -/
namespace Five.Search14
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000

structure Ray where
  a : ℚ
  b : ℚ
  c : ℚ

def cut (u v : Ray) := u.a*v.b-u.b*v.a
def cap (d : ℚ) (u v : Ray) : Prop :=
  0 < cut u v ∧ (v.b*u.c-u.b*v.c)^2+(u.a*v.c-v.a*u.c)^2 ≤ d*cut u v^2

instance (d u v) : Decidable (cap d u v) := by unfold cap; infer_instance

def cycle (d : ℚ) (r : Ray) : Ray → List Ray → Bool
  | u,[] => decide (cap d u r)
  | u,v::t => decide (cap d u v) && cycle d r v t

noncomputable section
def ok (p q : ℝ) (u : Ray) := (u.a:ℝ)*p+(u.b:ℝ)*q ≤ (u.c:ℝ)
def σ (p q : ℝ) (u : Ray) := (u.a:ℝ)*q-(u.b:ℝ)*p
def τ (p q : ℝ) (u : Ray) := (u.a:ℝ)*p+(u.b:ℝ)*q
def key (p q : ℝ) (u : Ray) := τ p q u/σ p q u
variable {p q : ℝ} {u v : Ray} {d : ℚ}

lemma bound (h : cap d u v) (g : ok p q u) (k : ok p q v)
    (l : 0 ≤ σ p q u) (r : σ p q v ≤ 0) : p^2+q^2 ≤ (d:ℝ) := by
  let D := (u.a:ℝ)*v.b-(u.b:ℝ)*v.a
  let X := (v.b:ℝ)*u.c-(u.b:ℝ)*v.c
  let Y := (u.a:ℝ)*v.c-(v.a:ℝ)*u.c
  have det : 0 < D := by
    have a := (Rat.cast_pos (K:=ℝ)).mpr h.1
    unfold cut at a
    push_cast at a
    exact a
  have gap : X^2+Y^2 ≤ (d:ℝ)*D^2 := by
    have a := (Rat.cast_le (K:=ℝ)).mpr h.2
    unfold cut at a
    push_cast at a
    exact a
  have m : D*(p^2+q^2) ≤ X*p+Y*q := by
    have a := mul_le_mul_of_nonneg_left g (neg_nonneg.mpr r)
    have b := mul_le_mul_of_nonneg_left k l
    unfold ok at g k
    unfold σ at a b
    unfold D X Y
    linarith only [a,b]
  have pos : 0 ≤ p^2+q^2 := by positivity
  rcases pos.eq_or_lt with z|z
  · rw [←z]
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos det)
    exact le_trans (by positivity) gap
  have a := pow_le_pow_left₀ (mul_nonneg det.le z.le) m 2
  have b := mul_le_mul_of_nonneg_right gap z.le
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos det) z)
  linarith only [a,b,sq_nonneg (X*q-Y*p)]

lemma increase (h : cap d u v) (pos : 0 < p^2+q^2)
    (s : 0 < σ p q u*σ p q v) : key p q u < key p q v := by
  have d0 := (Rat.cast_pos (K:=ℝ)).mpr h.1
  unfold cut at d0; push_cast at d0
  have a : τ p q u*σ p q v < τ p q v*σ p q u := by
    unfold τ σ
    linarith only [mul_pos d0 pos]
  unfold key
  have su := left_ne_zero_of_mul s.ne'
  have sv := right_ne_zero_of_mul s.ne'
  apply lt_of_mul_lt_mul_right _ s.le
  calc
    _ = τ p q u*σ p q v := by rw [←mul_assoc,div_mul_cancel₀ _ su]
    _ < τ p q v*σ p q u := a
    _ = _ := by rw [mul_comm (σ p q u),←mul_assoc,div_mul_cancel₀ _ sv]

def order (p q : ℝ) (u v : Ray) : Prop :=
 (0 ≤ σ p q u → 0 < σ p q v ∧ (0 < σ p q u → key p q u < key p q v)) ∧
 (σ p q v ≤ 0 → σ p q u < 0 ∧ (σ p q v < 0 → key p q u < key p q v))

lemma next (h : cap d u v) (g : ok p q u) (k : ok p q v)
    (pos : 0 < p^2+q^2) (large : (d:ℝ) < p^2+q^2) : order p q u v := by
  constructor
  · intro a
    have b := lt_of_not_ge (fun e => large.not_ge (bound h g k a e))
    exact ⟨b,fun t => increase h pos (mul_pos t b)⟩
  intro a
  have b := lt_of_not_ge (fun e => large.not_ge (bound h g k e a))
  exact ⟨b,fun t => increase h pos (mul_pos_of_neg_of_neg b t)⟩

lemma chain {r : Ray} (a : order p q u v) (b : order p q v r) : order p q u r := by
  constructor
  · intro s
    obtain ⟨x,g⟩ := a.1 s
    obtain ⟨y,h⟩ := b.1 x.le
    exact ⟨y,fun t => (g t).trans (h x)⟩
  intro s
  obtain ⟨x,g⟩ := b.2 s
  obtain ⟨y,h⟩ := a.2 x.le
  exact ⟨y,fun t => (h x).trans (g t)⟩

lemma walk {r : Ray} {t : List Ray} (z : cycle d r u t=true)
    (g : ok p q u) (h : ok p q r) (f : ∀ v ∈ t, ok p q v)
    (pos : 0 < p^2+q^2) (large : (d:ℝ) < p^2+q^2) : order p q u r := by
  induction t generalizing u with
  | nil =>
    rw [cycle,decide_eq_true_eq] at z
    exact next z g h pos large
  | cons v a ih =>
    rw [cycle,Bool.and_eq_true,decide_eq_true_eq] at z
    rw [List.forall_mem_cons] at f
    exact chain (next z.1 g f.1 pos large) (ih z.2 f.1 f.2)

theorem upper {t : List Ray} (z : cycle d u u t=true)
    (f : ∀ v ∈ u::t, ok p q v) (nn : 0 ≤ d) : p^2+q^2 ≤ (d:ℝ) := by
  by_contra! large
  have pos := (Rat.cast_nonneg.mpr nn).trans_lt large
  rw [List.forall_mem_cons] at f
  have both := walk z f.1 f.1 f.2 pos large
  rcases le_total 0 (σ p q u) with h|h
  · have a := both.1 h
    exact (a.2 a.1).false
  have a := both.2 h
  exact (a.2 a.1).false
#print axioms upper
end
end Five.Search14
