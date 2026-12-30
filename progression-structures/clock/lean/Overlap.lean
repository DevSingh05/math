import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors

/-! Arithmetic of differences of two complete rational grids and
the count lost when fractions with large common divisors are removed. -/
namespace GridOverlap
open Finset

/-- The numerator on the common grid after clearing the two denominators. -/
theorem clear_denominators {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (a b c d : ℕ) (m : ℤ)
    (he : ((a:ℝ)/h - (b:ℝ)/k) - ((c:ℝ)/h - (d:ℝ)/k) = m) :
    a*k + d*h ≡ c*k + b*h [MOD h*k] := by
  rw [Nat.modEq_iff_dvd]
  refine ⟨-m, ?_⟩
  have e : (c:ℝ)*k + (b:ℝ)*h - ((a:ℝ)*k + (d:ℝ)*h) =
      (h:ℝ)*k*(-(m:ℝ)) := by
    field_simp at he
    linarith
  push_cast
  exact_mod_cast e

theorem second_residue {h k a b c d : ℕ} (hk : 0 < k)
    (he : a*k + d*h ≡ c*k + b*h [MOD h*k]) :
    b ≡ d [MOD k / Nat.gcd k h] := by
  have em : d*h ≡ b*h [MOD k] := by
    have h0 := he.of_mul_left h
    have h1 : a*k ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have h2 : c*k ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [zero_add] using ((h1.add_right (d*h)).symm.trans
      (h0.trans (h2.add_right (b*h))))
  exact Nat.ModEq.cancel_right_div_gcd hk em.symm

theorem bucket {h k b : ℕ} (hk : 0 < k) (hb : b < k) :
    b / (k / Nat.gcd k h) < Nat.gcd k h := by
  have hd := Nat.gcd_dvd_left k h
  have hp := Nat.div_pos (Nat.le_of_dvd hk hd) (Nat.pos_of_dvd_of_pos hd hk)
  rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_div_cancel' hd]
  exact hb

theorem decode {h k a b c d : ℕ} (hk : 0 < k)
    (ha : a < h) (hc : c < h)
    (he : a*k + d*h ≡ c*k + b*h [MOD h*k])
    (hb : b / (k / Nat.gcd k h) = d / (k / Nat.gcd k h)) :
    a=c ∧ b=d := by
  let p := k / Nat.gcd k h
  have r : b%p = d%p := second_residue hk he
  have e : b=d := by
    calc
      b = b%p+p*(b/p) := (Nat.mod_add_div b p).symm
      _ = d%p+p*(d/p) := by rw [r,show b/p = d/p from hb]
      _ = d := Nat.mod_add_div _ _
  subst d
  have x := Nat.ModEq.add_right_cancel' (b*h) he
  exact ⟨(Nat.ModEq.mul_right_cancel' hk.ne' x).eq_of_lt_of_lt ha hc,rfl⟩

/-- The fibre need not contain all representations of the difference. -/
theorem fibre {h k : ℕ} (hk : 0 < k) (s : Finset (ℕ × ℕ))
    (a : ∀ x ∈ s, x.1 < h) (b : ∀ x ∈ s, x.2 < k)
    (common : ∀ x ∈ s, ∀ y ∈ s, x.1*k + y.2*h ≡ y.1*k + x.2*h [MOD h*k]) :
    s.card ≤ Nat.gcd h k := by
  rw [Nat.gcd_comm]
  refine le_trans (b := (range (Nat.gcd k h)).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun x => x.2/(k/Nat.gcd k h))
    (fun x hx => mem_range.mpr (bucket hk (b x hx))) ?_
  intro x hx y hy eq
  have p := decode hk (a x hx) (a y hy) (common x hx y hy) eq
  exact Prod.ext p.1 p.2

open scoped Classical in
noncomputable def pairs (h k : ℕ) (t : ℝ) : Finset (ℕ × ℕ) :=
  (range h ×ˢ range k).filter (fun x => ∃ z : ℤ,
    ((x.1:ℝ)/h - (x.2:ℝ)/k) - t = z)

/-- Any prescribed difference modulo one occurs at most gcd(h,k) times. -/
theorem multiplicity {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (t : ℝ) :
    (pairs h k t).card ≤ Nat.gcd h k := by
  classical
  apply fibre hk
  · intro x hx
    exact mem_range.mp (mem_product.mp (mem_filter.mp hx).1).1
  · intro x hx
    exact mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2
  · intro x hx y hy
    obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    refine clear_denominators hh hk _ _ _ _ (z-u) ?_
    rw [Int.cast_sub]
    linarith

def multiples (h e : ℕ) := (range h).filter (fun a => e ∣ a)

theorem count_multiples {h e : ℕ} (hh : 0 < h) (he : e ∣ h) :
    (multiples h e).card ≤ h/e := by
  have ep := Nat.pos_of_dvd_of_pos he hh
  refine le_trans (b := (range (h/e)).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun a => a/e) (fun a ha => ?_) ?_
  · apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul ep,Nat.div_mul_cancel he]
    exact mem_range.mp (mem_filter.mp ha).1
  · intro a ha b hb eq
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun n => n*e) eq).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))

def lost (h L : ℕ) := (range h).filter (fun a => L < Nat.gcd a h)

/-- Charge a removed position to its actual common divisor. -/
theorem lost_count {h : ℕ} (hh : 0 < h) (L : ℕ) :
    (lost h L).card ≤ ∑ e ∈ h.divisors with L < e, h/e := by
  let S := h.divisors.filter (fun e => L < e)
  have sub : lost h L ⊆ S.biUnion (multiples h) := by
    intro a ha
    obtain ⟨hi,he⟩ := mem_filter.mp ha
    have hm : Nat.gcd a h ∈ S := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hh.ne'⟩,he⟩
    exact mem_biUnion.mpr ⟨_,hm,mem_filter.mpr ⟨hi,Nat.gcd_dvd_left _ _⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ he => count_multiples hh (Nat.mem_divisors.mp (mem_filter.mp he).1).1))

/-- Among lifts of one centre, the gcd recovers both indices. -/
theorem lift_unique {a b h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hc : (a:ℝ)/h = (b:ℝ)/k) (hg : Nat.gcd a h = Nat.gcd b k) :
    a = b ∧ h = k := by
  have eq : a*k = b*h := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp hc
  have e : Nat.gcd a h * k = Nat.gcd a h * h := by
    rw [← Nat.gcd_mul_right, eq, Nat.mul_comm h k, Nat.gcd_mul_right, hg]
  have kh := Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a hh) e
  subst k
  exact ⟨Nat.eq_of_mul_eq_mul_right hh eq,rfl⟩

theorem lifts (s : Finset (ℕ × ℕ)) (L : ℕ) (t : ℝ)
    (pos : ∀ x ∈ s, 0 < x.2)
    (eq : ∀ x ∈ s, (x.1:ℝ)/x.2 = t)
    (small : ∀ x ∈ s, Nat.gcd x.1 x.2 ≤ L) : s.card ≤ L := by
  refine le_trans (b := (Icc 1 L).card) ?_ (by simp [Nat.card_Icc])
  refine card_le_card_of_injOn (fun x => Nat.gcd x.1 x.2)
    (fun x hx => mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ (pos x hx),small x hx⟩) ?_
  intro x hx y hy e
  have p := lift_unique (pos x hx) (pos y hy) ((eq x hx).trans (eq y hy).symm) e
  exact Prod.ext p.1 p.2

theorem lift_to_lcm {a h l : ℕ} (hh : 0 < h) (hd : h ∣ l) :
    ((a:ℝ)/h)*l = (a:ℝ)*((l/h : ℕ):ℝ) := by
  have he : (h:ℝ)*((l/h : ℕ):ℝ) = l := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [← he,←mul_assoc,div_mul_cancel₀ _ (by positivity : (h:ℝ) ≠ 0)]

/-- A pair with nonzero circular difference at most r produces
a positive grid index no larger than floor(r * lcm). -/
theorem nearby_index {a b h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (ha : a < h) (hb : b < k)
    (hd : (a:ℝ)/h ≠ (b:ℝ)/k)
    {r : ℝ} {m : ℤ} (hr : |((a:ℝ)/h - (b:ℝ)/k) - m| ≤ r) :
    ∃ i ∈ Icc 1 ⌊r * (Nat.lcm h k:ℝ)⌋₊,
      (a,b) ∈ pairs h k (i / (Nat.lcm h k:ℝ)) ∪ pairs h k (-(i / (Nat.lcm h k:ℝ))) := by
  classical
  let l := Nat.lcm h k
  have hl : 0 < (l:ℝ) := by exact_mod_cast Nat.lcm_pos hh hk
  let n : ℤ := (a:ℤ)*((l/h : ℕ):ℤ)-(b:ℤ)*((l/k : ℕ):ℤ)-m*l
  have e : (n:ℝ) = ((a:ℝ)/h - (b:ℝ)/k - m)*l := by
    simp only [n,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [sub_mul,sub_mul, lift_to_lcm hh (Nat.dvd_lcm_left h k),
      lift_to_lcm hk (Nat.dvd_lcm_right h k)]
  have hn : n ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at e
    have et := (mul_eq_zero.mp e.symm).resolve_right hl.ne'
    have h1 : (a:ℝ)/h < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast ha)
    have h2 : (b:ℝ)/k < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hb)
    have h3 : 0 ≤ (a:ℝ)/h := by positivity
    have h4 : 0 ≤ (b:ℝ)/k := by positivity
    have h5 : (-1:ℝ) < (m:ℝ) := by linarith
    have h6 : (m:ℝ) < 1 := by linarith
    have h7 : (-1:ℤ) < m := by exact_mod_cast h5
    have h8 : m < (1:ℤ) := by exact_mod_cast h6
    have h9 : m=0 := by omega
    rw [h9,Int.cast_zero] at et
    exact hd (by linarith)
  have he : (n.natAbs:ℝ) ≤ r*l := by
    have e1 : (n.natAbs:ℝ) = |(n:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
    rw [e1,e,abs_mul,abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right hr hl.le
  refine ⟨n.natAbs, mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,Nat.le_floor he⟩, ?_⟩
  have he' : (n:ℝ)/l = ((a:ℝ)/h - (b:ℝ)/k)-m := (div_eq_iff hl.ne').mpr e
  have hx : (a,b) ∈ range h ×ˢ range k := mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩
  rcases Int.natAbs_eq n with h|h
  · have f : (n:ℝ) = (n.natAbs:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) h
    rw [f] at he'
    exact mem_union_left _ (mem_filter.mpr ⟨hx,m,by dsimp only; change _ - _ - (n.natAbs:ℝ)/l = _; linarith⟩)
  · have f : (n:ℝ) = -(n.natAbs:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) h
    rw [f,neg_div] at he'
    exact mem_union_right _ (mem_filter.mpr ⟨hx,m,by dsimp only; change _ - _ - -((n.natAbs:ℝ)/l) = _; linarith⟩)

/-- Ordered pairs of unequal centres whose circular distance is at most r.
The radius is allowed to exceed one half. -/
theorem nearby {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (s : Finset (ℕ × ℕ)) (r : ℝ) (hr : 0 ≤ r)
    (inside : ∀ x ∈ s, x.1 < h ∧ x.2 < k)
    (different : ∀ x ∈ s, (x.1:ℝ)/h ≠ (x.2:ℝ)/k)
    (close : ∀ x ∈ s, ∃ m : ℤ, |(x.1:ℝ)/h - (x.2:ℝ)/k - m| ≤ r) :
    (s.card:ℝ) ≤ 2*h*k*r := by
  classical
  let L := Nat.lcm h k
  let G := Nat.gcd h k
  let K := ⌊r*(L:ℝ)⌋₊
  let I := Icc 1 K
  let S := fun i : ℕ => pairs h k ((i:ℝ)/L) ∪ pairs h k (-((i:ℝ)/L))
  have hs : s ⊆ I.biUnion S := by
    intro x hx
    obtain ⟨ha,hb⟩ := inside x hx
    obtain ⟨_,hm⟩ := close x hx
    exact mem_biUnion.mpr (nearby_index hh hk ha hb (different x hx) hm)
  have ct : s.card ≤ K * (2*G) := by
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    have h1 : ∑ i ∈ I, (S i).card ≤ ∑ _i ∈ I, 2*G := by
      apply sum_le_sum
      intro i _
      refine (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add (multiplicity hh hk _) (multiplicity hh hk _)
    simpa [I,sum_const,smul_eq_mul,Nat.card_Icc] using h1
  have eg : (G:ℝ)*L = (h:ℝ)*k := by exact_mod_cast Nat.gcd_mul_lcm h k
  calc
    _ ≤ (K:ℝ)*(2*G) := by exact_mod_cast ct
    _ ≤ (r*L)*(2*G) := by gcongr;exact Nat.floor_le (by positivity)
    _ = 2*h*k*r := by linear_combination 2*r*eg

theorem unequal_cost {a b u v S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hS : S ≤ 2*a*b*(u+v)) :
    S*(2*min u v) ≤ 8*a*b*u*v := by
  refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans ?_
  have e : (u+v)*min u v ≤ 2*u*v := by
    rcases le_total u v with h|h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 4*a*b)]

theorem inverse_squares {J H : ℕ} (hj : 0 < J) (hjh : J ≤ H) :
    (∑ e ∈ Ico J H, (1:ℝ) / ((e:ℝ)+1)^2) ≤ 1/(J:ℝ) := by
  let f := fun n : ℕ => -1/(n:ℝ)
  calc
    _ ≤ ∑ e ∈ Ico J H, (f (e+1) - f e) := by
      refine sum_le_sum fun e he => ?_
      have hp : 0 < (e:ℝ) := by exact_mod_cast hj.trans_le (mem_Ico.mp he).1
      unfold f
      push_cast
      field_simp
      linarith
    _ = f H - f J := sum_Ico_sub f hjh
    _ ≤ _ := by
      unfold f
      rw [neg_div, neg_div]
      linarith [show (0:ℝ) ≤ 1/H by positivity]

theorem weighted_row {h J H : ℕ} (hh : 0 < h) (hH : h ≤ H) :
    ((lost h J).card:ℝ)/(h:ℝ)^2 ≤
      ∑ e ∈ Ico J H, ∑ k ∈ Icc 1 H,
        if h=(e+1)*k then ((1:ℝ)/((e:ℝ)+1)^2)*(1/(k:ℝ)) else 0 := by
  let S := h.divisors.filter fun e => J < e
  let g := fun e : ℕ =>
      ∑ k ∈ Icc 1 H, if h=(e+1)*k then ((1:ℝ)/((e:ℝ)+1)^2)*(1/(k:ℝ)) else 0
  have sub : S.image (fun e => e-1) ⊆ Ico J H := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨hm,hj⟩ := mem_filter.mp he
    have eh := Nat.le_of_dvd hh (Nat.mem_divisors.mp hm).1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have inj : Set.InjOn (fun e => e-1) (↑S : Set ℕ) := by
    intro i hi j hj e
    have hx := (mem_filter.mp hi).2
    have hy := (mem_filter.mp hj).2
    dsimp only at e
    omega
  have count : ((lost h J).card:ℝ) ≤ ∑ e ∈ S, ((h/e:ℕ):ℝ) := by
    exact_mod_cast lost_count hh J
  calc
    _ ≤ (∑ e ∈ S, ((h/e:ℕ):ℝ))/(h:ℝ)^2 := by gcongr
    _ = ∑ e ∈ S, g (e-1) := by
      rw [sum_div]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hm,hj⟩ := mem_filter.mp he
      have dv := (Nat.mem_divisors.mp hm).1
      have ep := Nat.pos_of_dvd_of_pos dv hh
      have hp := Nat.div_pos (Nat.le_of_dvd hh dv) ep
      have eq := Nat.mul_div_cancel' dv
      have m : h/e ∈ Icc 1 H := mem_Icc.mpr
        ⟨hp,(Nat.div_le_self _ _).trans hH⟩
      unfold g
      rw [sum_eq_single_of_mem (h/e) m]
      · have add : (↑(e-1:ℕ):ℝ)+1=e := by exact_mod_cast Nat.sub_add_cancel ep
        rw [Nat.sub_add_cancel ep,eq,if_pos rfl,add]
        have hc : (e:ℝ)*((h/e:ℕ):ℝ) = h := by exact_mod_cast eq
        rw [← hc]
        field_simp
      · intro k _ hk
        rw [Nat.sub_add_cancel ep,if_neg]
        intro e'
        exact hk (Nat.eq_of_mul_eq_mul_left ep (e'.symm.trans eq.symm))
    _ = ∑ e ∈ S.image (fun e => e-1), g e := (sum_image inj).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg sub ?_
      intro i _ _
      exact sum_nonneg fun k _ => by split_ifs <;> positivity

theorem harmonic_loss {J H : ℕ} (hj : 0 < J) (hjh : J ≤ H) :
    (∑ h ∈ Icc 1 H, ((lost h J).card:ℝ)/(h:ℝ)^2)
        ≤ (1/(J:ℝ)) * ∑ k ∈ Icc 1 H, (1:ℝ)/(k:ℝ) := by
  apply le_trans (sum_le_sum fun h hh =>
    weighted_row (J:=J) (show 0 < h from (mem_Icc.mp hh).1) (mem_Icc.mp hh).2)
  rw [sum_comm]
  apply le_trans (b := (∑ e ∈ Ico J H, (1:ℝ)/((e:ℝ)+1)^2) *
    ∑ k ∈ Icc 1 H, (1:ℝ)/(k:ℝ))
  · rw [sum_mul]
    apply sum_le_sum
    intro e _
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro k _
    rw [sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  · exact mul_le_mul_of_nonneg_right (inverse_squares hj hjh)
      (sum_nonneg fun _ _ => by positivity)

/-- The harmonic bound for all cutoffs, including J above the whole range. -/
theorem all_cutoffs {J : ℕ} (hj : 0 < J) (H : ℕ) :
    (∑ h ∈ Icc 1 H, ((lost h J).card:ℝ)/(h:ℝ)^2)
        ≤ (1/(J:ℝ)) * ∑ k ∈ Icc 1 H, (1:ℝ)/(k:ℝ) := by
  by_cases e : J ≤ H
  · exact harmonic_loss hj e
  have ez : ∀ h ∈ Icc 1 H, lost h J = ∅ := by
    intro h hh
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hg := Nat.le_of_dvd (show 0 < h from (mem_Icc.mp hh).1) (Nat.gcd_dvd_right a h)
    have hm := (mem_filter.mp ha).2
    have hb := (mem_Icc.mp hh).2
    omega
  rw [sum_eq_zero fun i hi => by rw [ez i hi]; simp]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

noncomputable def radius (J T : ℝ) (h : ℕ) := J/(T*(h:ℝ)^2)

theorem weighted_radius (J T : ℝ) (H : ℕ) :
    (∑ h ∈ Icc 1 H, h * radius J T h) =
      (J/T) * ∑ h ∈ Icc 1 H, (1:ℝ)/(h:ℝ) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro h hh
  have hn : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from (mem_Icc.mp hh).1)
  unfold radius
  by_cases ht : T = 0
  · simp [ht]
  · field_simp

theorem unequal_total (J T : ℝ) (H : ℕ) :
    (∑ h ∈ Icc 1 H, ∑ k ∈ Icc 1 H, 8 * h * k * radius J T h * radius J T k)
        = 8 * ((J/T)*(∑ h ∈ Icc 1 H, (1:ℝ)/(h:ℝ)))^2 := by
  rw [← weighted_radius J T H, sq, sum_mul, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem equal_total (J T : ℝ) (H : ℕ) :
    J * (∑ h ∈ Icc 1 H, h * (2 * radius J T h)) =
      2 * J^2 / T * (∑ h ∈ Icc 1 H, (1:ℝ)/(h:ℝ)) := by
  have eq : (∑ h ∈ Icc 1 H, h * (2 * radius J T h)) =
      2 * ∑ h ∈ Icc 1 H, h * radius J T h := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,weighted_radius]
  ring

#print axioms all_cutoffs
#print axioms weighted_radius
#print axioms unequal_total
#print axioms equal_total
#print axioms clear_denominators
#print axioms second_residue
#print axioms bucket
#print axioms decode
#print axioms fibre
#print axioms multiplicity
#print axioms count_multiples
#print axioms lost_count
#print axioms lift_unique
#print axioms lifts
#print axioms lift_to_lcm
#print axioms nearby_index
#print axioms nearby
#print axioms unequal_cost
#print axioms inverse_squares
#print axioms weighted_row
#print axioms harmonic_loss
end GridOverlap
