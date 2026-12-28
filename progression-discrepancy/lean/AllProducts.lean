import Shadow

/-!
A product bound for an arbitrary finite set of positive integers.
For each product k, count pairs of representations in the order d ≤ e,
then double this count. In this order the reduced numerator of d/e is
at most the denominator, so the sum in each row admits a uniform bound.

The cubic estimate uses every level of the run length. Counting the
multiples at level h bounds h² times the number of runs reaching h.
-/

open Finset Real
noncomputable section
namespace ProductShadow

variable {H d : ℕ} {S E : Finset ℕ}

/-- Count reduced numerators when every member of S is at least d. -/
lemma upper_den_count (hp : 0 < d) (hS : ∀ e ∈ S, d ≤ e) (b : ℕ) :
    (S.filter fun e => den d e = b).card ≤ b := by
  have hc : (Icc 1 b).card = b := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  apply le_trans _ hc.le
  apply card_le_card_of_injOn (num d)
  · intro e he
    obtain ⟨hes,heb⟩ := mem_filter.mp he
    have he' := hp.trans_le (hS e hes)
    apply mem_Icc.mpr
    refine ⟨num_pos hp e, ?_⟩
    apply (Nat.mul_le_mul_right_iff he').mp
    rw [cross, ← heb]
    exact Nat.mul_le_mul_left _ (hS e hes)
  · intro e he f hf hef
    have hea := (mem_filter.mp he).2
    have hfa := (mem_filter.mp hf).2
    apply Nat.mul_left_cancel (num_pos hp e)
    calc
      _ = den d e * d := cross _ _
      _ = den d f * d := by rw [hea,hfa]
      _ = _ := by rw [hef,cross]

lemma upper_small_den (H R : ℕ) (hdp : 0 < d) (hS : ∀ e ∈ S, d ≤ e) :
    (∑ e ∈ S with den d e ≤ R, encounters H d e) ≤ (R:ℝ)*(H:ℝ) := by
  let E := S.filter fun e => den d e ≤ R
  have hepos (e : ℕ) (he : e ∈ E) : 0 < e :=
    hdp.trans_le (hS e (mem_filter.mp he).1)
  have hmap (e : ℕ) (he : e ∈ E) : den d e ∈ Icc 1 R :=
    mem_Icc.mpr ⟨den_pos d (hepos e he),(mem_filter.mp he).2⟩
  change (∑ e ∈ E, encounters H d e) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap (encounters H d)]
  calc
    _ ≤ ∑ _b ∈ Icc 1 R, (H:ℝ) := by
      apply sum_le_sum
      intro b hb
      have hp : 0 < (b:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
      have hc : (E.filter fun e => den d e = b).card ≤ b := by
        refine (card_le_card ?_).trans (upper_den_count hdp hS b)
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
      calc
        _ ≤ ∑ _e ∈ E with den d _e = b, (H:ℝ)/b := by
          apply sum_le_sum
          intro e he
          obtain ⟨hem,heb⟩ := mem_filter.mp he
          simpa only [heb] using encounters_le H d (hepos e hem)
        _ = (((E.filter fun e => den d e = b).card:ℝ))*((H:ℝ)/b) := by
          rw [sum_const,nsmul_eq_mul]
        _ ≤ (b:ℝ)*((H:ℝ)/b) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = (H:ℝ) := by field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

lemma upper_row_bound (H : ℕ) (hdp : 0 < d) (hS : ∀ e ∈ S, d ≤ e) (hd : d ∈ S) :
    (∑ e ∈ S, encounters H d e) ≤ 2*H*√(S.card:ℝ) := by
  let r := √(S.card:ℝ)
  let R := ⌊r⌋₊
  have hn := card_pos.mpr (show S.Nonempty from ⟨d,hd⟩)
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r^2 = (S.card:ℝ) := Real.sq_sqrt (by positivity)
  have hR : (R:ℝ) ≤ r := Nat.floor_le hr.le
  have hlarge : (∑ e ∈ S with ¬ den d e ≤ R, encounters H d e) ≤ H*r := by
    calc
      _ ≤ ∑ _e ∈ S with ¬ den d _e ≤ R, (H:ℝ)/r := by
        apply sum_le_sum
        intro e he
        obtain ⟨hes,hden⟩ := mem_filter.mp he
        have he' := hdp.trans_le (hS e hes)
        have hden' : R+1 ≤ den d e := Nat.succ_le_of_lt (lt_of_not_ge hden)
        have heR : r < (den d e:ℝ) :=
          (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast hden')
        exact (encounters_le H d he').trans (div_le_div_of_nonneg_left
          (by positivity) hr heR.le)
      _ = (((S.filter fun e => ¬ den d e ≤ R).card:ℝ))*((H:ℝ)/r) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ (S.card:ℝ)*((H:ℝ)/r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ = H*r := by rw [← hr₂]; field_simp
  rw [← sum_filter_add_sum_filter_not S (fun e => den d e ≤ R) (encounters H d)]
  calc
    _ ≤ (R:ℝ)*(H:ℝ)+H*r := add_le_add (upper_small_den H R hdp hS) hlarge
    _ ≤ r*(H:ℝ)+H*r := add_le_add (mul_le_mul_of_nonneg_right hR (by positivity)) le_rfl
    _ = 2*H*r := by ring

/-- Products of a given value, with second base at least the first. -/
def upperCount (S : Finset ℕ) (x : ℕ × ℕ) : ℝ :=
  ∑ e ∈ S with x.1 ≤ e, if e ∣ value x then (1:ℝ) else 0

lemma triangle (P : Finset (ℕ × ℕ)) :
    (P.card:ℝ)^2 ≤ 2*∑ x ∈ P, ∑ y ∈ P, if x.1 ≤ y.1 then (1:ℝ) else 0 := by
  calc
    _ = ∑ _x ∈ P, ∑ _y ∈ P, (1:ℝ) := by rw [sq]; simp [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ P, ∑ y ∈ P,
        ((if x.1 ≤ y.1 then (1:ℝ) else 0) + (if y.1 ≤ x.1 then (1:ℝ) else 0)) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      rcases le_total x.1 y.1 with h | h
      · rw [if_pos h]
        split <;> norm_num
      · rw [if_pos h]
        split <;> norm_num
    _ = _ := by
      simp only [sum_add_distrib]
      rw [two_mul]
      congr 1
      exact sum_comm

lemma upper_count_fiber (hS : ∀ d ∈ S, 0 < d) (H k : ℕ) :
    (multiplicity S H k)^2 ≤
      2*∑ x ∈ pairs S H with value x = k, upperCount S x := by
  let P := (pairs S H).filter fun x => value x = k
  refine (triangle P).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply sum_le_sum
  intro x hx
  rw [upperCount,sum_boole,sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    obtain ⟨hyp,hxy⟩ := mem_filter.mp hy
    obtain ⟨hym,hyv⟩ := mem_filter.mp hyp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hym).1,hxy⟩,y.2,?_⟩
    exact (mem_filter.mp hx).2.trans hyv.symm
  · intro y hy z hz hyz
    obtain ⟨hym,hyv⟩ := mem_filter.mp (mem_filter.mp hy).1
    have hzv := (mem_filter.mp (mem_filter.mp hz).1).2
    apply Prod.ext hyz
    apply Nat.mul_left_cancel (hS _ (mem_product.mp hym).1)
    unfold value at hyv hzv
    rw [hyv,hyz,hzv]

lemma arbitrary_energy (hS : ∀ d ∈ S, 0 < d) (H : ℕ) :
    (∑ k ∈ shadow S H, (multiplicity S H k)^2) ≤ (S.card:ℝ)*(4*H*√(S.card:ℝ)) := by
  have hmap (x : ℕ × ℕ) (hx : x ∈ pairs S H) : value x ∈ shadow S H :=
    mem_image_of_mem value hx
  calc
    _ ≤ ∑ k ∈ shadow S H, 2*∑ x ∈ pairs S H with value x = k, upperCount S x := by
      exact sum_le_sum fun k _ => upper_count_fiber hS H k
    _ = 2*∑ d ∈ S, ∑ i ∈ Icc 1 H, upperCount S (d,i) := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hmap (upperCount S),pairs,sum_product]
    _ ≤ 2*∑ _d ∈ S, 2*(H:ℝ)*√(S.card:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro d hd
      let T := S.filter fun e => d ≤ e
      have hdT : d ∈ T := mem_filter.mpr ⟨hd,le_rfl⟩
      have hT (e : ℕ) (he : e ∈ T) : d ≤ e := (mem_filter.mp he).2
      calc
        _ = ∑ e ∈ T, encounters H d e := by
          simp only [upperCount,value]
          rw [sum_comm]
          apply sum_congr rfl
          intro e he
          change (∑ i ∈ Icc 1 H, if e ∣ d*i then (1:ℝ) else 0) = encounters H d e
          rw [sum_boole]
          rfl
        _ ≤ _ := upper_row_bound H (hS _ hd) hT hdT
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The product set contains at least H sqrt(card S) / 4 distinct integers. -/
theorem arbitrary_lower (hS : ∀ d ∈ S, 0 < d) (H : ℕ) :
    (H:ℝ)*√(S.card:ℝ) ≤ 4*((shadow S H).card:ℝ) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rcases Nat.eq_zero_or_pos S.card with h0 | hn
  · simp [h0]
  have hcs := sum_mul_sq_le_sq_mul_sq (shadow S H) (fun _ => (1:ℝ)) (multiplicity S H)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,total] at hcs
  have henergy := hcs.trans (mul_le_mul_of_nonneg_left (arbitrary_energy hS H)
    (by positivity))
  apply (mul_le_mul_iff_right₀ (show 0 < (S.card:ℝ)*H*√(S.card:ℝ) by positivity)).mp
  calc
    _ = ((S.card:ℝ)*H)^2 := by
      calc
        _ = (S.card:ℝ)*H^2*√(S.card:ℝ)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ _ := henergy
    _ = _ := by ring

/-- Equivalent squared bound in the natural numbers. -/
theorem arbitrary_squared (hS : ∀ d ∈ S, 0 < d) (H : ℕ) :
    H^2*S.card ≤ 16*(shadow S H).card^2 := by
  have h := pow_le_pow_left₀ (by positivity) (arbitrary_lower hS H) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, show (4:ℝ)^2 = 16 by norm_num] at h
  exact_mod_cast h

/-- A run of r consecutive multiples has length at most the size of E. -/
lemma run_length_le {r q : ℕ} (hq : 0 < q)
    (hm : ∀ i : ℕ, 1 ≤ i → i ≤ r → q*i ∈ E) : r ≤ E.card := by
  have hc : (Icc 1 r).card = r := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  apply hc.symm.le.trans
  apply card_le_card_of_injOn (fun i => q*i)
  · intro i hi
    exact hm i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  · intro i hi j hj hij
    exact Nat.mul_left_cancel hq hij

/-- At level h every base counted in the filter has h multiples in E. -/
lemma run_level (hS : ∀ q ∈ S, 0 < q) (r : ℕ → ℕ)
    (hm : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ r q → q*i ∈ E) (h : ℕ) :
    h^2 * (S.filter fun q => h ≤ r q).card ≤ 16 * E.card^2 := by
  let T := S.filter fun q => h ≤ r q
  have ht (q : ℕ) (hq : q ∈ T) : 0 < q := hS q (mem_filter.mp hq).1
  have hsub : shadow T h ⊆ E := by
    intro k hk
    obtain ⟨q,hq,i,hi,hih,rfl⟩ := mem_shadow.mp hk
    obtain ⟨hqs,hr⟩ := mem_filter.mp hq
    exact hm q hqs i hi (hih.trans hr)
  exact (arbitrary_squared ht h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hsub) 2))

lemma cube_by_levels (r : ℕ) :
    r^3 ≤ 3*∑ i ∈ range r, (i+1)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.mul_add]
    calc
      _ ≤ (r+1)^3 + (3*r+2) := Nat.le_add_right _ _
      _ = r^3 + 3*(r+1)^2 := by ring
      _ ≤ _ := Nat.add_le_add_right ih _

lemma run_cube (hS : ∀ q ∈ S, 0 < q) (r : ℕ → ℕ)
    (hm : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ r q → q*i ∈ E) :
    (∑ q ∈ S, (r q)^3) ≤ 48 * E.card^3 := by
  have level (q : ℕ) (hq : q ∈ S) :
      (r q)^3 ≤ 3 * ∑ i ∈ range E.card, if i+1 ≤ r q then (i+1)^2 else 0 := by
    have hle := run_length_le (hS q hq) (hm q hq)
    have hf : ((range E.card).filter fun i => i+1 ≤ r q) = range (r q) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hf]
    exact cube_by_levels (r q)
  calc
    _ ≤ ∑ q ∈ S, 3 * ∑ i ∈ range E.card, if i+1 ≤ r q then (i+1)^2 else 0 :=
      sum_le_sum level
    _ = 3 * ∑ i ∈ range E.card, ∑ q ∈ S, if i+1 ≤ r q then (i+1)^2 else 0 := by
      rw [← mul_sum,sum_comm]
    _ ≤ 3 * ∑ _i ∈ range E.card, 16 * E.card^2 := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      exact run_level hS r hm (i+1)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]; ring

/-- Cubic cost of positive runs of multiples in a common exceptional set.
Neither a maximality assumption on r nor a dyadic condition on S is needed. -/
theorem run_cost (hS : ∀ q ∈ S, 0 < q) (r : ℕ → ℕ)
    (hr : ∀ q ∈ S, 1 ≤ r q)
    (hm : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ r q → q*i ∈ E) :
    (∑ q ∈ S, (r q + 1)^3) ≤ 384 * E.card^3 := by
  calc
    _ ≤ ∑ q ∈ S, 8 * (r q)^3 := by
      apply sum_le_sum
      intro q hq
      have h : r q + 1 ≤ 2 * r q := by have := hr q hq; omega
      exact (Nat.pow_le_pow_left h 3).trans_eq (by rw [mul_pow]; norm_num)
    _ = 8 * ∑ q ∈ S, (r q)^3 := by rw [mul_sum]
    _ ≤ 8 * (48 * E.card^3) := Nat.mul_le_mul_left _ (run_cube hS r hm)
    _ = _ := by ring

/-- Real excess bound once splitting gives the pointwise squared inequality. -/
theorem run_excess (hS : ∀ q ∈ S, 0 < q) (r : ℕ → ℕ)
    (hr : ∀ q ∈ S, 1 ≤ r q)
    (hm : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ r q → q*i ∈ E)
    (R : ℕ → ℝ) (B : ℝ)
    (hsplit : ∀ q ∈ S, (R q)^2 ≤ 4*B^2*((r q:ℝ)+1)^3) :
    (∑ q ∈ S, (1+(R q)^2)) ≤ 384 * (1+4*B^2) * (E.card:ℝ)^3 := by
  have hc : (∑ q ∈ S, ((r q:ℝ)+1)^3) ≤ 384 * (E.card:ℝ)^3 := by
    exact_mod_cast run_cost hS r hr hm
  calc
    _ ≤ ∑ q ∈ S, (1+4*B^2)*((r q:ℝ)+1)^3 := by
      apply sum_le_sum
      intro q hq
      rw [add_mul,one_mul]
      apply add_le_add _ (hsplit q hq)
      exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    _ = (1+4*B^2) * ∑ q ∈ S, ((r q:ℝ)+1)^3 := by rw [mul_sum]
    _ ≤ (1+4*B^2) * (384 * (E.card:ℝ)^3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- The first missing multiple follows a positive run of length at most #E. -/
lemma first_missing {q : ℕ} (hq : 0 < q) (hbad : q ∈ E) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ E.card ∧ q*(r+1) ∉ E ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ r → q*i ∈ E := by
  have hex : ∃ n : ℕ, q*(n+1) ∉ E := by
    by_contra! h
    have hm (i : ℕ) (hi : 1 ≤ i) (_hi' : i ≤ E.card + 1) : q*i ∈ E := by
      simpa only [Nat.sub_add_cancel hi] using h (i-1)
    exact Nat.not_succ_le_self _ (run_length_le hq hm)
  let r := Nat.find hex
  have hmiss : q*(r+1) ∉ E := Nat.find_spec hex
  have hr : 1 ≤ r := by
    by_contra! hl
    have hz : r = 0 := by omega
    apply hmiss
    simpa only [hz,zero_add,mul_one] using hbad
  have hm (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ r) : q*i ∈ E := by
    have hlt : i-1 < r := by omega
    have hm' : ¬ q*(i-1+1) ∉ E := Nat.find_min hex hlt
    simpa only [Nat.sub_add_cancel hi, not_not] using hm'
  exact ⟨r,hr,run_length_le hq hm,hmiss,hm⟩

/-- Given splitting at good multiples through #E + 1, the whole excess over
positive exceptional bases in S is at most a constant times (#E)^3. -/
theorem split_excess (hS : ∀ q ∈ S, 0 < q) (hsub : S ⊆ E)
    (R : ℕ → ℝ) (B : ℝ)
    (hsplit : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ E.card+1 → q*i ∉ E →
      (R q)^2 ≤ 4*B^2*(i:ℝ)^3) :
    (∑ q ∈ S, (1+(R q)^2)) ≤ 384 * (1+4*B^2) * (E.card:ℝ)^3 := by
  have hex (q : ℕ) (hq : q ∈ S) := first_missing (hS q hq) (hsub hq)
  let r (q : ℕ) := if hq : q ∈ S then Classical.choose (hex q hq) else 0
  have hs (q : ℕ) (hq : q ∈ S) :
      1 ≤ r q ∧ r q ≤ E.card ∧ q*(r q+1) ∉ E ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ r q → q*i ∈ E := by
    simp only [r,dif_pos hq]
    exact Classical.choose_spec (hex q hq)
  refine run_excess hS r (fun q hq => (hs q hq).1) (fun q hq => (hs q hq).2.2.2) R B ?_
  intro q hq
  obtain ⟨_,hr,hmiss,_⟩ := hs q hq
  simpa only [Nat.cast_add,Nat.cast_one] using
    hsplit q hq (r q+1) (by omega) (Nat.add_le_add_right hr 1) hmiss

end ProductShadow
