import UniformBound

/-! Arbitrarily tight rational upper comparisons for the exact contact
scale. Each ticket stores brackets for the monic root and for sqrt(6).
The envelope uses only additions and multiplications over the rationals. -/
namespace Five.Box7.ScaleCheck
open Digits Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000
set_option exponentiation.threshold 6000

structure Ticket where
  lo : ℚ
  hi : ℚ
  lower : ℚ
  upper : ℚ

private def left : ℚ := 1.580541467905 * Origin.fac
private def right : ℚ := 1.580541467908 * Origin.fac

private def pos (l : List ℤ) := l.map (fun a => max a 0)
private def neg (l : List ℤ) := l.map (fun a => max (-a) 0)

private def evalQ (x : ℚ) : List ℤ → ℚ
  | [] => 0
  | a::l => a + x * evalQ x l

private def sideQ (f : List ℤ → List ℤ) (p : Entry) (x y : ℚ) : ℚ :=
  evalQ x (f p.a) + y*evalQ x (f p.b)

private def balanceQ (z : ℚ) (c : Ticket) : ℚ :=
  z * (sideQ pos Origin.den c.lo c.lower - sideQ neg Origin.den c.hi c.upper) -
    (sideQ pos Origin.sc c.hi c.upper - sideQ neg Origin.sc c.lo c.lower)

def valid (c : Ticket) (z : ℚ) : Prop :=
  0 < z ∧ left ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ right ∧
  0 < evalQ c.lo Origin.monic ∧ evalQ c.hi Origin.monic < 0 ∧
  0 < c.lower ∧ c.lower^2 < 6 ∧ 0 < c.upper ∧ 6 < c.upper^2 ∧ 0 < balanceQ z c

instance (c : Ticket) (z : ℚ) : Decidable (valid c z) := by
  unfold valid;infer_instance

noncomputable section

private def side (f : List ℤ → List ℤ) (p : Entry) (x y : ℝ) : ℝ :=
  horner x (f p.a) + y*horner x (f p.b)
private abbrev Box := (ℝ × ℝ) × (ℝ × ℝ)
private def balance (z : ℝ) (p : Box) :=
  z * (side pos Origin.den p.1.1 p.1.2 - side neg Origin.den p.2.1 p.2.2) -
    (side pos Origin.sc p.2.1 p.2.2 - side neg Origin.sc p.1.1 p.1.2)
private def box (c : Ticket) : Box := ((c.lo,c.lower),(c.hi,c.upper))

private lemma eval_cast (x : ℚ) (l : List ℤ) : (evalQ x l : ℝ) = horner x l := by
  induction l with
  | nil => simp [evalQ,horner]
  | cons a l ih => simp [evalQ,horner,ih]

private lemma balance_cast (z : ℚ) (c : Ticket) :
    (balanceQ z c : ℝ) = balance z (box c) := by
  simp [balanceQ,balance,box,sideQ,side,eval_cast]

private theorem pair {x y : ℝ} (p : 0 ≤ x) (q : x ≤ y) (l : List ℤ) (h : ∀ i ∈ l, 0 ≤ i) :
    0 ≤ horner x l ∧ horner x l ≤ horner y l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp h
    obtain ⟨k,t⟩ := ih g
    rw [horner,horner]
    exact ⟨add_nonneg (by exact_mod_cast f) (mul_nonneg p k),
      add_le_add le_rfl (mul_le_mul q t k (p.trans q))⟩

private theorem side_mono {f : List ℤ → List ℤ} (h : ∀ l, ∀ i ∈ f l, 0 ≤ i)
    {x y u v : ℝ} (px : 0 ≤ x) (lx : x ≤ u) (py : 0 ≤ y) (ly : y ≤ v) (t : Entry) :
    side f t x y ≤ side f t u v := by
  obtain ⟨_,a⟩ := pair px lx (f t.a) (h _)
  obtain ⟨b,c⟩ := pair px lx (f t.b) (h _)
  exact add_le_add a (mul_le_mul ly c b (py.trans ly))

private lemma pos_ok : ∀ l, ∀ i ∈ pos l, 0 ≤ i := by
  intro l i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact le_max_right _ _

private lemma neg_ok : ∀ l, ∀ i ∈ neg l, 0 ≤ i := by
  intro l i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact le_max_right _ _

private theorem split_sum (x : ℝ) (l : List ℤ) :
    horner x (pos l) - horner x (neg l) = horner x l := by
  induction l with
  | nil => simp [pos,neg,horner]
  | cons a l ih =>
    have eq : ((max a 0:ℤ):ℝ) - ((max (-a) 0:ℤ):ℝ) = a := by
      exact_mod_cast (show max a 0 - max (-a) 0 = a by omega)
    unfold pos neg at *
    simp only [List.map_cons,horner]
    linear_combination eq+x*ih

private theorem side_eq (t : Entry) (x : ℝ) :
    side pos t x (√6) - side neg t x (√6) = t.ev x := by
  unfold side Entry.ev
  linear_combination split_sum x t.a + √6 * split_sum x t.b

private theorem horner_cont (l : List ℤ) : Continuous (fun x => horner x l) := by
  induction l with
  | nil => exact continuous_const
  | cons h l ih => exact continuous_const.add (continuous_id.mul ih)
private theorem side_cont (f : List ℤ → List ℤ) (p : Entry) :
    Continuous (fun q : ℝ × ℝ => side f p q.1 q.2) :=
  ((horner_cont (f p.a)).comp continuous_fst).add
    (continuous_snd.mul ((horner_cont (f p.b)).comp continuous_fst))

private theorem balance_cont (z : ℝ) : Continuous (balance z) :=
  (continuous_const.mul (((side_cont pos Origin.den).comp continuous_fst).sub
    ((side_cont neg Origin.den).comp continuous_snd))).sub
      (((side_cont pos Origin.sc).comp continuous_snd).sub
        ((side_cont neg Origin.sc).comp continuous_fst))
private theorem inside :
    0 < (left:ℝ) ∧ (left:ℝ) < Origin.alpha ∧ Origin.alpha < (right:ℝ) := by
  have b := Origin.range Origin.isolated.1
  norm_num [left,right,Origin.fac] at b ⊢
  constructor <;> linarith only [b]

private theorem in_box {x : ℝ} (l : (left:ℝ) ≤ x) (r : x ≤ (right:ℝ)) :
    Origin.coarse.mem x := by
  have eq : x = (Origin.fac:ℝ)*(x/Origin.fac) := by
    rw [mul_div_cancel₀ _ (by norm_num [Origin.fac] : (Origin.fac:ℝ) ≠ 0)]
  rw [eq]
  apply Origin.inCoarse <;>
    norm_num [Origin.lo,Origin.hi,left,right,Origin.fac] at * <;> linarith only [l,r]

private theorem decreasing {x : ℝ} (l : (left:ℝ) ≤ x) (r : x ≤ (right:ℝ)) :
    (0 < horner x Origin.monic ↔ x < Origin.alpha) ∧
    (horner x Origin.monic < 0 ↔ Origin.alpha < x) := by
  obtain ⟨_,a,b⟩ := inside
  obtain ⟨w,u,t⟩ := Tight.dd (in_box l r) (in_box a.le b.le) Origin.monic
  have wn : w < 0 := Tight.I.below u (by decide +kernel)
  rw [Origin.isolated.2,sub_zero] at t
  rw [t]
  constructor
  · rw [mul_pos_iff]
    constructor
    · rintro (⟨_,p⟩ | ⟨p,_⟩)
      · exact False.elim (wn.not_ge p.le)
      · exact sub_neg.mp p
    · intro h;exact Or.inr ⟨sub_neg.mpr h,wn⟩
  · constructor
    · intro h
      by_contra! q
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr q) wn.le)
    · intro h; exact mul_neg_of_pos_of_neg (sub_pos.mpr h) wn

private def realValid (v : Box) (z : ℝ) : Prop :=
  0 < z ∧ (left:ℝ) ≤ v.1.1 ∧ v.1.1 < v.2.1 ∧ v.2.1 ≤ (right:ℝ) ∧
  0 < horner v.1.1 Origin.monic ∧ horner v.2.1 Origin.monic < 0 ∧
  0 < v.1.2 ∧ v.1.2^2 < 6 ∧ 0 < v.2.2 ∧ 6 < v.2.2^2 ∧ 0 < balance z v

private lemma cast_valid (c : Ticket) (z : ℚ) : valid c z ↔ realValid (box c) z := by
  unfold realValid valid
  rw [←balance_cast]
  simp only [box,←eval_cast,←Rat.cast_zero (α:=ℝ),
    ←Rat.cast_ofNat (α:=ℝ) 6, ←Rat.cast_pow,Rat.cast_lt,Rat.cast_le]

private theorem accepted {v : Box} {z : ℝ} (h : realValid v z) :
    Origin.scale < z := by
  obtain ⟨zp,l,r,t,sign1,sign2,w,u,f,g,k⟩ := h
  have x1 := (decreasing l (r.le.trans t)).1.mp sign1
  have x2 := (decreasing (l.trans r.le) t).2.mp sign2
  have y1 : v.1.2 ≤ √6 := Real.le_sqrt_of_sq_le u.le
  have y2 : √6 ≤ v.2.2 := Real.sqrt_le_iff.mpr ⟨f.le,g.le⟩
  have x0 := inside.1.trans_le l
  have a := side_mono pos_ok x0.le x1.le w.le y1
  have b := side_mono neg_ok (x0.trans x1).le x2.le (Real.sqrt_nonneg _) y2
  have d : side pos Origin.den v.1.1 v.1.2 - side neg Origin.den v.2.1 v.2.2 ≤ Origin.divisor :=
    (sub_le_sub (a _) (b _)).trans_eq (side_eq _ _)
  have c := side_mono pos_ok (x0.trans x1).le x2.le (Real.sqrt_nonneg _) y2 Origin.sc
  have e := side_mono neg_ok x0.le x1.le w.le y1 Origin.sc
  have s : Origin.sc.ev Origin.alpha ≤
      side pos Origin.sc v.2.1 v.2.2 - side neg Origin.sc v.1.1 v.1.2 :=
    (side_eq _ _).symm.trans_le (sub_le_sub c e)
  exact (div_lt_iff₀ Origin.denpos).mpr
    (s.trans_lt ((sub_pos.mp k).trans_le (mul_le_mul_of_nonneg_left d zp.le)))
private theorem complete {z : ℚ} (h : Origin.scale < (z:ℝ)) :
    ∃ c : Ticket, valid c z := by
  have p : (0:ℝ) < z := lt_trans (lt_of_lt_of_le (by norm_num) Origin.scale_interval.1.le) h
  let a := Origin.alpha
  let b := √6
  have pb : 0 < b := by unfold b;positivity
  have exactCenter : 0 < balance z ((a,b),(a,b)) := by
    dsimp only [balance,a,b]
    rw [side_eq,side_eq]
    exact sub_pos.mpr ((div_lt_iff₀ Origin.denpos).mp h)
  have openB : IsOpen {x : Box | 0 < balance z x} := isOpen_lt continuous_const (balance_cont z)
  obtain ⟨r,rp,good⟩ := Metric.isOpen_iff.mp openB _ exactCenter
  obtain ⟨l,hl,lu⟩ := exists_rat_btwn
    (show max (left:ℝ) (a-r) < a from max_lt inside.2.1 (sub_lt_self _ rp))
  obtain ⟨u,ul,hu⟩ := exists_rat_btwn
    (show a < min (right:ℝ) (a+r) from lt_min inside.2.2 (lt_add_of_pos_right _ rp))
  obtain ⟨s,hs,sg⟩ := exists_rat_btwn
    (show max 0 (b-r) < b from max_lt pb (sub_lt_self _ rp))
  obtain ⟨t,tb,ht⟩ := exists_rat_btwn (show b < b+r from lt_add_of_pos_right _ rp)
  have d (x y : ℝ) (lo : x-r < y) (hi : y < x+r) : dist y x < r := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [lo,hi]
  have l0 := (max_lt_iff.mp hl).1
  have u0 := (lt_min_iff.mp hu).1
  have s0 := (max_lt_iff.mp hs).1
  have den : b^2=6 := sq_sqrt (by norm_num)
  refine ⟨⟨l,u,s,t⟩,(cast_valid _ _).mpr ?_⟩
  refine ⟨p,l0.le,lu.trans ul,u0.le,
    (decreasing l0.le (lu.trans inside.2.2).le).1.mpr lu,?_,s0,?_,pb.trans tb,?_,?_⟩
  · exact (decreasing (inside.2.1.trans ul).le u0.le).2.mpr ul
  · exact ((sq_lt_sq₀ s0.le pb.le).mpr sg).trans_eq den
  · exact den.symm.trans_lt ((sq_lt_sq₀ pb.le (pb.trans tb).le).mpr tb)
  · change box ⟨l,u,s,t⟩ ∈ {x | 0 < balance z x}
    apply good
    rw [Metric.mem_ball]
    change dist (((l:ℝ),(s:ℝ)),((u:ℝ),(t:ℝ))) ((a,b),(a,b)) < r
    simp only [Prod.dist_eq,max_lt_iff]
    exact ⟨⟨d _ _ (max_lt_iff.mp hl).2 (by linarith only [lu,rp]),
      d _ _ (max_lt_iff.mp hs).2 (by linarith only [sg,rp])⟩,
      ⟨d _ _ (by linarith only [ul,rp]) (lt_min_iff.mp hu).2,
      d _ _ (by linarith only [tb,rp]) ht⟩⟩

theorem exact_check (z : ℚ) : (∃ c : Ticket, valid c z) ↔ Origin.scale < (z:ℝ) := by
  constructor
  · rintro ⟨c,h⟩
    exact accepted ((cast_valid _ _).mp h)
  · exact complete

#print axioms exact_check
end
end Five.Box7.ScaleCheck
