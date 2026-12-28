import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Consecutive singular levels in a two-word hierarchy

* `word_singular` forces a singular transition from exact sampled cancellation.
* `word_gap` tests a finite string of substitutions between successive singular
  levels. It proves that the ratio of length gcds is even, and that its
  prime divisors are at most 2 B².
* `prime_support` and `power_divides` iterate this arithmetic conclusion.

The hypotheses about zero or bounded sampled sums are supplied by the
discrepancy and tiling arguments in the accompanying proof. This file
does not assume any bound on the number of intervening transitions.
-/
namespace Towers.Gap

abbrev Pair := ℤ × ℤ
abbrev Step := Pair × Pair

def small (B : ℕ) (u : Pair) : Prop := u.1.natAbs ≤ B ∧ u.2.natAbs ≤ B
def dot (q u : Pair) : ℤ := q.1*u.1 + q.2*u.2
def det (u v : Pair) : ℤ := u.1*v.2 - u.2*v.1
def act (M : Step) (u : Pair) : Pair := (dot M.1 u, dot M.2 u)
def run : List Step → Pair → Pair
  | [], u => u
  | M :: ms, u => run ms (act M u)

def regular (B : ℕ) (M : Step) : Prop :=
  small B M.1 ∧ small B M.2 ∧ det M.1 M.2 ≠ 0

variable {B ℓ : ℕ} {p u q : Pair} {ms : List Step}

theorem det_bound (hp : small B p) (hu : small B u) :
    (det p u).natAbs ≤ 2*B^2 := by
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, pow_two, two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hp.1 hu.2) (Nat.mul_le_mul hp.2 hu.1)

theorem det_step (M : Step) (p u : Pair) :
    det (act M p) (act M u) = det M.1 M.2 * det p u := by
  simp only [act, dot, det]
  ring

/-- Small nonzero determinants cannot introduce a large prime across any gap. -/
theorem pullback (e : ℕ) (he : Nat.Prime e) (hbig : 2*B^2 < e)
    (hms : ∀ M ∈ ms, regular B M) (hp : small B p) (hu : small B u)
    (hd : (e : ℤ) ∣ det (run ms p) (run ms u)) :
    det (run ms p) (run ms u) = 0 := by
  have hprime : Prime (e : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have vanish : ∀ a b : Pair, small B a → small B b → (e : ℤ) ∣ det a b → det a b = 0 := by
    intro a b ha hb hdiv
    by_contra h
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.natAbs_natCast] at hle
    exact (Nat.not_le_of_gt hbig) (hle.trans (det_bound ha hb))
  suffices ∀ (ls : List Step) (x y : Pair), (∀ M ∈ ls, regular B M) →
      ((e : ℤ) ∣ det x y → det x y = 0) →
      ((e : ℤ) ∣ det (run ls x) (run ls y) → det (run ls x) (run ls y) = 0) from
    this ms p u hms (vanish p u hp hu) hd
  intro ls
  induction ls with
  | nil => exact fun _ _ _ h => h
  | cons M ls ih =>
    intro x y hs hxy
    apply ih (act M x) (act M y) (fun N h => hs N (List.mem_cons_of_mem _ h))
    rw [det_step]
    intro h
    rcases hprime.dvd_or_dvd h with hM | h
    · obtain ⟨ha,hb,hn⟩ := hs M (by simp)
      exact (hn (vanish _ _ ha hb hM)).elim
    · rw [hxy h, mul_zero]

theorem nonsingular_keeps_nonzero (hms : ∀ M ∈ ms, det M.1 M.2 ≠ 0)
    (hp : p ≠ (0,0)) : run ms p ≠ (0,0) := by
  induction ms generalizing p with
  | nil => exact hp
  | cons M ls ih =>
    apply ih (fun N h => hms N (List.mem_cons_of_mem _ h))
    intro h
    have hn := hms M (by simp)
    have hz (v : Pair) : det p v = 0 := by
      apply (mul_eq_zero.mp _).resolve_left hn
      rw [← det_step, h]
      simp [det]
    have h₀ := hz (0,1)
    have h₁ := hz (1,0)
    simp [det] at h₀ h₁
    exact hp (Prod.ext h₀ h₁)

/-- The same row kills the signed column but sees a nonzero length.
Consequently the columns are independent. -/
theorem independent (hp : p ≠ (0,0)) (hz : dot q p = 0) (hn : dot q u ≠ 0) :
    det p u ≠ 0 := by
  intro hd
  have h₁ : dot q u * p.1 = 0 := by
    calc
      _ = dot q p * u.1 + q.2 * det p u := by unfold dot det; ring
      _ = 0 := by rw [hz, hd]; ring
  have h₂ : dot q u * p.2 = 0 := by
    calc
      _ = dot q p * u.2 - q.1 * det p u := by unfold dot det; ring
      _ = 0 := by rw [hz, hd]; ring
  exact hp (Prod.ext ((mul_eq_zero.mp h₁).resolve_left hn)
    ((mul_eq_zero.mp h₂).resolve_left hn))

/-- Adjugation on the two columns shows that the prime divides the determinant
unless it divides both entries of the final row. -/
theorem row_divides (he : Nat.Prime ℓ) (hz : dot q p = 0)
    (hd : (ℓ : ℤ) ∣ dot q u) (hnd : ¬ (ℓ : ℤ) ∣ det p u) :
    (ℓ : ℤ) ∣ q.1 ∧ (ℓ : ℤ) ∣ q.2 := by
  have hprime : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  constructor
  · apply Or.resolve_right (hprime.dvd_or_dvd _) hnd
    rw [show q.1 * det p u = dot q p * u.2 - dot q u * p.2 by unfold dot det; ring, hz,
      zero_mul, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hd _)
  · apply Or.resolve_right (hprime.dvd_or_dvd _) hnd
    rw [show q.2 * det p u = dot q u * p.1 - dot q p * u.1 by unfold dot det; ring, hz,
      zero_mul, sub_zero]
    exact dvd_mul_of_dvd_left hd _

/-- Given cancellation in one row, every prime divisor of its normalized
output length is at most 2 B², regardless of the number of intervening steps. -/
theorem prime_bound (hms : ∀ M ∈ ms, regular B M)
    (hp : small B p) (hu : small B u) (hq : small B q)
    (hp0 : p ≠ (0,0)) (hz : dot q (run ms p) = 0) (hn : dot q (run ms u) ≠ 0)
    (he : Nat.Prime ℓ) (hd : (ℓ : ℤ) ∣ dot q (run ms u)) : ℓ ≤ 2*B^2 := by
  by_contra! hbig
  have hreg : ∀ M ∈ ms, det M.1 M.2 ≠ 0 := fun M h => (hms M h).2.2
  have hi := independent (nonsingular_keeps_nonzero hreg hp0) hz hn
  obtain ⟨h₁, h₂⟩ := row_divides he hz hd (fun h => hi (pullback ℓ he hbig hms hp hu h))
  have vanish (x : ℤ) (hx : x.natAbs ≤ B) (hdiv : (ℓ : ℤ) ∣ x) : x = 0 := by
    by_contra h
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.natAbs_natCast] at hle
    have : B ≤ 2*B^2 := by
      have hb : 0 < B := lt_of_lt_of_le (Int.natAbs_pos.mpr h) hx
      rw [pow_two, two_mul]
      exact (Nat.le_mul_of_pos_right B hb).trans (Nat.le_add_right _ _)
    exact (Nat.not_le_of_gt hbig) (hle.trans (hx.trans this))
  apply hn
  simp [dot, vanish _ hq.1 h₁, vanish _ hq.2 h₂]

/-- At a singular count step, every column is proportional to the new
length pair. A primitive length pair therefore has small entries. -/
theorem normalized_small {M : Step} {a b g : ℕ} {v : Pair}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hc : a.Coprime b)
    (h₁ : small B M.1) (h₂ : small B M.2) (hdet : det M.1 M.2 = 0)
    (hl : act M v = ((g : ℤ)*a, (g : ℤ)*b)) :
    small B ((a : ℤ), (b : ℤ)) := by
  have hn : (g : ℤ) ≠ 0 := by omega
  have hn' : (b : ℤ) ≠ 0 := by omega
  have col (x y : ℤ) (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) (hnx : x ≠ 0)
      (hd : x * ((g : ℤ) * b) - y * ((g : ℤ) * a) = 0) : a ≤ B ∧ b ≤ B := by
    have h : x * b = y * a := by
      apply mul_left_cancel₀ hn
      rw [show (g : ℤ) * (x * b) = x * ((g : ℤ) * b) by ring, sub_eq_zero.mp hd]
      ring
    have hny : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hnx hn' (h.trans (zero_mul _))
    have habs := congrArg Int.natAbs h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    constructor
    · apply le_trans _ hx
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnx)
      exact hc.dvd_of_dvd_mul_right (habs.symm ▸ dvd_mul_left a y.natAbs)
    · apply le_trans _ hy
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr hny)
      exact hc.symm.dvd_of_dvd_mul_right (habs ▸ dvd_mul_left b x.natAbs)
  have hz (w : Pair) : det (act M w) ((g : ℤ)*a, (g : ℤ)*b) = 0 := by
    rw [← hl, det_step, hdet, zero_mul]
  simp only [small, Int.natAbs_natCast]
  by_cases hx : M.1.1 = 0
  · have hy : M.1.2 ≠ 0 := by
      intro hy
      have h := congrArg Prod.fst hl
      simp [act, dot, hx, hy, hg.ne', ha.ne'] at h
    apply col _ _ h₁.2 h₂.2 hy
    simpa [det, act, dot] using hz (0,1)
  · apply col _ _ h₁.1 h₂.1 hx
    simpa [det, act, dot] using hz (1,0)

/-- A row of signs has sum bounded by its length and of the same parity. -/
theorem signed_sum (s : List ℤ) (hs : ∀ x ∈ s, x = 1 ∨ x = -1) :
    s.sum.natAbs ≤ s.length ∧ (2 : ℤ) ∣ s.sum - s.length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun y h => hs y (List.mem_cons_of_mem _ h))
    rw [List.sum_cons, List.length_cons]
    have h := Int.natAbs_add_le x s.sum
    rcases hs x (by simp) with rfl | rfl <;> omega

/-- A primitive pair of lengths has at least one odd component. -/
theorem signed_pair {a b : ℕ} (hc : a.Coprime b)
    (hu : small B ((a : ℤ), (b : ℤ))) {s t : List ℤ}
    (hs : ∀ x ∈ s, x = 1 ∨ x = -1) (ht : ∀ x ∈ t, x = 1 ∨ x = -1)
    (ha : s.length = a) (hb : t.length = b) :
    small B (s.sum, t.sum) ∧ (s.sum, t.sum) ≠ ((0,0) : Pair) := by
  obtain ⟨h₁,h₂⟩ := signed_sum s hs
  obtain ⟨h₃,h₄⟩ := signed_sum t ht
  simp only [small, Int.natAbs_natCast] at hu
  refine ⟨⟨h₁.trans (ha ▸ hu.1),h₃.trans (hb ▸ hu.2)⟩, ?_⟩
  intro h
  have h₅ : s.sum = 0 := congrArg Prod.fst h
  have h₆ : t.sum = 0 := congrArg Prod.snd h
  have h₇ := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
  rw [hc.gcd_eq_one] at h₇
  omega

/-- At a singular output, the residue sums and normalized lengths are
proportional. Test arbitrarily long strings of tiles with bounded sign sums. -/
def bounded_sums (p u : Pair) : Prop :=
  ∃ D : ℕ, ∀ N : ℕ, ∃ z : Pair, (dot z p).natAbs ≤ D ∧ N ≤ (dot z u).natAbs

theorem cancellation {M : Step} (hdet : det M.1 M.2 = 0)
    (hb : bounded_sums (act M p) (act M u)) : dot M.1 p = 0 := by
  by_contra hn
  obtain ⟨D,hD⟩ := hb
  obtain ⟨z,hs,hl⟩ := hD (D * (dot M.1 u).natAbs + 1)
  have hd := det_step M p u
  rw [hdet, zero_mul] at hd
  have h : dot z (act M u) * dot M.1 p = dot z (act M p) * dot M.1 u := by
    calc
      _ = dot z (act M p) * dot M.1 u + z.2 * det (act M p) (act M u) := by
        simp only [act, dot, det]
        ring
      _ = _ := by rw [hd, mul_zero, add_zero]
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul] at he
  have hle : (dot z (act M u)).natAbs ≤ D * (dot M.1 u).natAbs := by
    apply le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn))
    rw [he]
    exact Nat.mul_le_mul_right _ hs
  omega

def width (x : Pair) : ℕ := Nat.gcd x.1.natAbs x.2.natAbs
def scale (n : ℕ) (x : Pair) : Pair := ((n : ℤ)*x.1, (n : ℤ)*x.2)

/-- The cancellation statement applies to the second output row as well. -/
theorem cancel_both {M : Step} (hdet : det M.1 M.2 = 0)
    (hb : bounded_sums (act M p) (act M u)) : act M p = (0,0) := by
  have hd : det M.2 M.1 = 0 := by
    rw [show det M.2 M.1 = -det M.1 M.2 by unfold det; ring, hdet, neg_zero]
  refine Prod.ext (cancellation hdet hb) (cancellation (M := (M.2, M.1)) (p := p)
    (u := u) hd ?_)
  obtain ⟨D,hD⟩ := hb
  refine ⟨D, fun N => ?_⟩
  obtain ⟨z,hs,hl⟩ := hD N
  refine ⟨(z.2,z.1), ?_⟩
  have h (v : Pair) : dot (z.2,z.1) (act (M.2,M.1) v) = dot z (act M v) := by
    simp only [act, dot]
    ring
  rw [h,h]
  exact ⟨hs,hl⟩

/-- The two columns agree modulo two at every subsequent level. -/
def same_parity (p u : Pair) : Prop := (2 : ℤ) ∣ p.1 - u.1 ∧ (2 : ℤ) ∣ p.2 - u.2

theorem parity_step (M : Step) (h : same_parity p u) :
    same_parity (act M p) (act M u) := by
  have row (v : Pair) : (2 : ℤ) ∣ dot v p - dot v u := by
    rw [show dot v p - dot v u = v.1 * (p.1-u.1) + v.2 * (p.2-u.2) by unfold dot; ring]
    exact dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2 _)
  exact ⟨row M.1, row M.2⟩

theorem parity_run (ms : List Step) (h : same_parity p u) :
    same_parity (run ms p) (run ms u) := by
  induction ms generalizing p u with
  | nil => exact h
  | cons M ls ih => exact ih (parity_step M h)

/-- Evenness needs no size bound on the steps and no regularity between them. -/
theorem even_factor {M : Step} (hdet : det M.1 M.2 = 0) (h : same_parity p u)
    (hb : bounded_sums (act M (run ms p)) (act M (run ms u))) :
    2 ∣ width (act M (run ms u)) := by
  have hz := parity_step M (parity_run ms h)
  rw [cancel_both hdet hb] at hz
  have even (x : ℤ) (hd : (2 : ℤ) ∣ 0 - x) : 2 ∣ x.natAbs := by
    have h : (2 : ℤ) ∣ x := by omega
    simpa using Int.natAbs_dvd_natAbs.mpr h
  exact Nat.dvd_gcd (even _ hz.1) (even _ hz.2)

/-- Any product killing a sampled column from coprime lengths contains a
singular transition. No upper bound on the count matrices is required. -/
theorem singular_of_zero {s t : List ℤ} (hc : s.length.Coprime t.length)
    (hs : ∀ x ∈ s, x = 1 ∨ x = -1) (ht : ∀ x ∈ t, x = 1 ∨ x = -1)
    (hz : run ms (s.sum,t.sum) = (0,0)) : ∃ M ∈ ms, det M.1 M.2 = 0 := by
  have hu : small (s.length + t.length) ((s.length : ℤ), (t.length : ℤ)) := by
    simp only [small, Int.natAbs_natCast]
    omega
  have hne := (signed_pair hc hu hs ht rfl rfl).2
  by_contra! h
  exact nonsingular_keeps_nonzero h hne hz

theorem width_scale (n : ℕ) (x : Pair) : width (scale n x) = n * width x := by
  simp only [width, scale, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

theorem act_scale (M : Step) (n : ℕ) (x : Pair) : act M (scale n x) = scale n (act M x) := by
  simp only [act, scale, dot]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem run_scale (ms : List Step) (n : ℕ) (x : Pair) :
    run ms (scale n x) = scale n (run ms x) := by
  induction ms generalizing x with
  | nil => rfl
  | cons M ls ih => rw [run, act_scale, ih, run]

/-- Two successive singular transitions T and M with any number of regular
steps in between. The lists s and t give the signs in one residue class
modulo g in the two words just produced by T. The hypothesis on bounded sums
tests concatenations of words just produced by M. The ratio is taken between
the actual gcds of the two pairs of lengths. -/
theorem singular_gap {T M : Step} {a b g : ℕ} {v : Pair} {s t : List ℤ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hc : a.Coprime b)
    (h₁ : small B T.1) (h₂ : small B T.2) (hT : det T.1 T.2 = 0)
    (hl : act T v = scale g ((a : ℤ), (b : ℤ)))
    (hs : ∀ x ∈ s, x = 1 ∨ x = -1) (ht : ∀ x ∈ t, x = 1 ∨ x = -1)
    (hsa : s.length = a) (htb : t.length = b)
    (hms : ∀ N ∈ ms, regular B N) (hq : small B M.1) (hM : det M.1 M.2 = 0)
    (hnext : 0 < (act M (run ms (act T v))).1)
    (hbound : bounded_sums (act M (run ms (s.sum, t.sum)))
                           (act M (run ms ((a : ℤ), (b : ℤ))))) :
    ∃ r : ℕ, width (act M (run ms (act T v))) = width (act T v) * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2 := by
  have hu := normalized_small ha hb hg hc h₁ h₂ hT hl
  obtain ⟨hp,hp0⟩ := signed_pair hc hu hs ht hsa htb
  have hz := cancellation hM hbound
  let u : Pair := ((a : ℤ), (b : ℤ))
  have hn : dot M.1 (run ms u) ≠ 0 := by
    rw [hl, run_scale, act_scale] at hnext
    change 0 < (g : ℤ) * dot M.1 (run ms u) at hnext
    intro h
    rw [h, mul_zero] at hnext
    exact (lt_irrefl _ hnext)
  refine ⟨width (act M (run ms u)), ?_, ?_, ?_⟩
  · have hw : width ((a : ℤ), (b : ℤ)) = 1 := by
      simpa [width] using hc.gcd_eq_one
    rw [hl, run_scale, act_scale, width_scale, width_scale, hw, mul_one]
  · apply even_factor hM _ hbound
    rw [← hsa, ← htb]
    exact ⟨(signed_sum s hs).2, (signed_sum t ht).2⟩
  · intro e he hd
    apply prime_bound hms hp hu hq hp0 hz hn he
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    exact dvd_trans hd (Nat.gcd_dvd_left _ _)

/-- Iterating the gap estimate leaves only a fixed finite prime set. -/
theorem prime_support {g : ℕ → ℕ}
    (hstep : ∀ j : ℕ, ∃ r : ℕ, g (j+1) = g j * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2) (j : ℕ)
    (he : Nat.Prime ℓ) (hd : ℓ ∣ g j) : ℓ ∣ g 0 ∨ ℓ ≤ 2*B^2 := by
  induction j with
  | zero => exact Or.inl hd
  | succ j ih =>
    obtain ⟨r,hr,_,hpr⟩ := hstep j
    rw [hr] at hd
    rcases he.dvd_mul.mp hd with h | h
    · exact ih h
    · exact Or.inr (hpr _ he h)

/-- Even ratios imply the increasing powers of two directly. -/
theorem power_divides {g : ℕ → ℕ}
    (hstep : ∀ j : ℕ, ∃ r : ℕ, g (j+1) = g j * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2) (j : ℕ) :
    g 0 * 2^j ∣ g j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨r,hr,h₂,_⟩ := hstep j
    rw [hr, pow_succ, ← Nat.mul_assoc]
    exact mul_dvd_mul ih h₂

/- Read one residue class of each word as a list. A Bool selects one of
the two lists. Concatenation at multiples of g preserves this sampling. -/
abbrev Words := List ℤ × List ℤ
abbrev Rule := List Bool × List Bool

def readTiles (W : Words) : List Bool → List ℤ
  | [] => []
  | false :: is => W.1 ++ readTiles W is
  | true :: is => W.2 ++ readTiles W is

def counts : List Bool → Pair
  | [] => (0,0)
  | false :: is => ((counts is).1+1, (counts is).2)
  | true :: is => ((counts is).1, (counts is).2+1)

def matrix (R : Rule) : Step := (counts R.1, counts R.2)
def substitute (R : Rule) (W : Words) : Words := (readTiles W R.1, readTiles W R.2)

def iterateRules : List Rule → Words → Words
  | [], W => W
  | R :: rs, W => iterateRules rs (substitute R W)

def column (f : List ℤ → ℤ) (W : Words) : Pair := (f W.1, f W.2)
def total (s : List ℤ) : ℤ := s.sum
def size (s : List ℤ) : ℤ := s.length

section Additive

variable {f : List ℤ → ℤ}

theorem column_tiles (h₀ : f [] = 0) (hadd : ∀ a b, f (a ++ b) = f a + f b)
    (W : Words) (is : List Bool) : f (readTiles W is) = dot (counts is) (column f W) := by
  induction is with
  | nil => simp [readTiles, h₀, dot, counts]
  | cons i is ih =>
    cases i <;> rw [readTiles, hadd, ih] <;> simp only [dot, counts, column] <;> ring

theorem column_rules (h₀ : f [] = 0) (hadd : ∀ a b, f (a ++ b) = f a + f b)
    (W : Words) (rs : List Rule) :
    column f (iterateRules rs W) = run (rs.map matrix) (column f W) := by
  induction rs generalizing W with
  | nil => rfl
  | cons R rs ih =>
    have h : column f (substitute R W) = act (matrix R) (column f W) :=
      Prod.ext (column_tiles h₀ hadd W R.1) (column_tiles h₀ hadd W R.2)
    rw [iterateRules, ih, h, List.map_cons, run]

end Additive

/-- Supply arbitrarily long sampled tile concatenations of bounded total.
Their count pairs witness exactly the hypothesis used in the gap theorem. -/
theorem tiling_test (W : Words) (rs : List Rule) (R : Rule)
    (hb : ∃ D : ℕ, ∀ N : ℕ, ∃ is : List Bool,
      let w := readTiles (substitute R (iterateRules rs W)) is
      w.sum.natAbs ≤ D ∧ N ≤ w.length) :
    bounded_sums (act (matrix R) (run (rs.map matrix) (column total W)))
      (act (matrix R) (run (rs.map matrix) (column size W))) := by
  have ht : ∀ a b, total (a ++ b) = total a + total b := by simp [total]
  have hl : ∀ a b, size (a ++ b) = size a + size b := by simp [size]
  have h (f : List ℤ → ℤ) (h₀ : f [] = 0) (hadd : ∀ a b, f (a ++ b) = f a + f b)
      (is : List Bool) :
      f (readTiles (substitute R (iterateRules rs W)) is) =
      dot (counts is) (act (matrix R) (run (rs.map matrix) (column f W))) := by
    rw [column_tiles h₀ hadd, ← column_rules h₀ hadd]
    have hr : ∀ U : Words, column f (substitute R U) = act (matrix R) (column f U) :=
      fun U => Prod.ext (column_tiles h₀ hadd U R.1) (column_tiles h₀ hadd U R.2)
    rw [hr]
  obtain ⟨D,hD⟩ := hb
  refine ⟨D, fun N => ?_⟩
  obtain ⟨is,hs,hn⟩ := hD N
  refine ⟨counts is, ?_⟩
  rw [← h total rfl ht, ← h size rfl hl]
  exact ⟨hs, by simpa [size] using hn⟩

/- Sample at positions 0, g, 2g, ... in words of length divisible by g. -/
def sample (g : ℕ) (s : List ℤ) : List ℤ :=
  (List.range (s.length / g)).map (fun i => s[i*g]?.getD 0)

def sampled (g : ℕ) (W : Words) : Words := (sample g W.1, sample g W.2)
def aligned (g : ℕ) (W : Words) : Prop := g ∣ W.1.length ∧ g ∣ W.2.length

section Sampling
variable {g : ℕ} {s t : List ℤ} {W : Words}

theorem sample_length (g : ℕ) (s : List ℤ) : (sample g s).length = s.length / g := by
  simp [sample]

theorem sample_sign (hg : 0 < g) (hd : g ∣ s.length)
    (h : ∀ x ∈ s, x = 1 ∨ x = -1) : ∀ x ∈ sample g s, x = 1 ∨ x = -1 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hlt := Nat.mul_lt_mul_of_pos_right (List.mem_range.mp hi) hg
  rw [Nat.div_mul_cancel hd] at hlt
  simpa only [List.getElem?_eq_getElem hlt, Option.getD_some] using h _ (List.getElem_mem hlt)

theorem sample_append (hg : 0 < g) (hs : g ∣ s.length) (ht : g ∣ t.length) :
    sample g (s ++ t) = sample g s ++ sample g t := by
  have h : (s.length + t.length) / g = s.length / g + t.length / g := by
    have hd : (s.length / g + t.length / g) * g = s.length + t.length := by
      rw [Nat.add_mul, Nat.div_mul_cancel hs, Nat.div_mul_cancel ht]
    exact (congrArg (· / g) hd.symm).trans (Nat.mul_div_cancel _ hg)
  simp only [sample, List.length_append, h, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hlt := Nat.mul_lt_mul_of_pos_right (List.mem_range.mp hi) hg
    rw [Nat.div_mul_cancel hs] at hlt
    rw [List.getElem?_append_left hlt]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.add_mul, Nat.div_mul_cancel hs]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem sample_tiles (hg : 0 < g) (hW : aligned g W) (is : List Bool) :
    g ∣ (readTiles W is).length ∧
    sample g (readTiles W is) = readTiles (sampled g W) is := by
  induction is with
  | nil => simp [readTiles, sample]
  | cons i is ih =>
    cases i
    · rw [readTiles, readTiles, List.length_append, sample_append hg hW.1 ih.1, ih.2]
      exact ⟨dvd_add hW.1 ih.1, rfl⟩
    · rw [readTiles, readTiles, List.length_append, sample_append hg hW.2 ih.1, ih.2]
      exact ⟨dvd_add hW.2 ih.1, rfl⟩

theorem sample_rule (hg : 0 < g) (hW : aligned g W) (R : Rule) :
    aligned g (substitute R W) ∧ sampled g (substitute R W) = substitute R (sampled g W) := by
  obtain ⟨ha,hb⟩ := sample_tiles hg hW R.1
  obtain ⟨hc,hd⟩ := sample_tiles hg hW R.2
  exact ⟨⟨ha,hc⟩, Prod.ext hb hd⟩

theorem sample_rules (hg : 0 < g) (hW : aligned g W) (rs : List Rule) :
    aligned g (iterateRules rs W) ∧ sampled g (iterateRules rs W) =
      iterateRules rs (sampled g W) := by
  induction rs generalizing W with
  | nil => exact ⟨hW,rfl⟩
  | cons R rs ih =>
    obtain ⟨ha,hb⟩ := sample_rule hg hW R
    rw [iterateRules, iterateRules, ← hb]
    exact ih ha

/-- An arbitrarily long sequence of whole final tiles with a bounded
step-g sum supplies the algebraic hypothesis at a consecutive singular gap. -/
theorem test_of_ap (hg : 0 < g) (hW : aligned g W) (rs : List Rule) (R : Rule)
    (hb : ∃ D : ℕ, ∀ N : ℕ, ∃ is : List Bool,
      let w := readTiles (substitute R (iterateRules rs W)) is
      (sample g w).sum.natAbs ≤ D ∧ N ≤ w.length / g) :
    bounded_sums (act (matrix R) (run (rs.map matrix) (column total (sampled g W))))
      (act (matrix R) (run (rs.map matrix) (column size (sampled g W)))) := by
  apply tiling_test
  obtain ⟨ha,hb'⟩ := sample_rules hg hW rs
  obtain ⟨hc,hd⟩ := sample_rule hg ha R
  obtain ⟨D,hD⟩ := hb
  refine ⟨D, fun N => ?_⟩
  obtain ⟨is,hs,hn⟩ := hD N
  refine ⟨is, ?_⟩
  rw [← hb', ← hd, ← (sample_tiles hg hc is).2]
  dsimp only
  rw [sample_length]
  exact ⟨hs,hn⟩

end Sampling

def common (W : Words) : ℕ := Nat.gcd W.1.length W.2.length

theorem common_width (W : Words) : common W = width (column size W) := by
  simp [common, width, column, size]

/-- Finite gap theorem stated directly for two sign words W and the
intervening substitutions rs followed by R. The input T certifies that
the initial lengths also came from a singular transition. The last
hypothesis is the consequence of a tiling and finite discrepancy at
the step common W, tested only on whole tiles. -/
theorem word_gap {W : Words} {T : Step} {v : Pair} (rs : List Rule) (R : Rule)
    (h₁ : small B T.1) (h₂ : small B T.2) (hT : det T.1 T.2 = 0)
    (hl : act T v = column size W)
    (ha : 0 < W.1.length) (hb : 0 < W.2.length)
    (hs : ∀ x ∈ W.1, x = 1 ∨ x = -1) (ht : ∀ x ∈ W.2, x = 1 ∨ x = -1)
    (hms : ∀ N ∈ rs.map matrix, regular B N) (hq : small B (matrix R).1)
    (hM : det (matrix R).1 (matrix R).2 = 0)
    (hnext : 0 < (substitute R (iterateRules rs W)).1.length)
    (hbound : ∃ D : ℕ, ∀ N : ℕ, ∃ is : List Bool,
      let w := readTiles (substitute R (iterateRules rs W)) is
      (sample (common W) w).sum.natAbs ≤ D ∧ N ≤ w.length / common W) :
    ∃ r : ℕ, common (substitute R (iterateRules rs W)) = common W * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2 := by
  let g := common W
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hw : aligned g W := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hsa : 0 < W.1.length / g := Nat.div_pos (Nat.le_of_dvd ha hw.1) hg
  have htb : 0 < W.2.length / g := Nat.div_pos (Nat.le_of_dvd hb hw.2) hg
  have hc : (W.1.length / g).Coprime (W.2.length / g) := Nat.coprime_div_gcd_div_gcd hg
  have hlen : act T v = scale g (↑(W.1.length / g), ↑(W.2.length / g)) := by
    have h (n : ℕ) (hd : g ∣ n) : (n : ℤ) = (g : ℤ) * ↑(n / g) := by
      rw [← Int.natCast_mul, Nat.mul_div_cancel' hd]
    rw [hl]
    exact Prod.ext (h _ hw.1) (h _ hw.2)
  have hadd : ∀ a b, size (a ++ b) = size a + size b := by simp [size]
  have hlast : column size (substitute R (iterateRules rs W)) =
      act (matrix R) (run (rs.map matrix) (act T v)) := by
    rw [hl, ← column_rules rfl hadd]
    exact Prod.ext (column_tiles rfl hadd _ R.1) (column_tiles rfl hadd _ R.2)
  have hn : 0 < (act (matrix R) (run (rs.map matrix) (act T v))).1 := by
    rw [← hlast]
    change 0 < ((substitute R (iterateRules rs W)).1.length : ℤ)
    omega
  have htest := test_of_ap hg hw rs R hbound
  have hnorm : column size (sampled g W) = (↑(W.1.length / g), ↑(W.2.length / g)) := by
    simp only [column, size, sampled, sample_length]
  rw [hnorm] at htest
  rw [common_width, common_width W, hlast, ← hl]
  exact singular_gap hsa htb hg hc h₁ h₂ hT hlen (sample_sign hg hw.1 hs)
    (sample_sign hg hw.2 ht) (sample_length _ _) (sample_length _ _) hms hq hM hn htest

/-- If a later pair has zero sums sampled at the current gcd, a singular
count matrix must occur somewhere in between. -/
theorem word_singular {W : Words} (rs : List Rule)
    (ha : 0 < W.1.length) (hs : ∀ x ∈ W.1, x = 1 ∨ x = -1)
    (ht : ∀ x ∈ W.2, x = 1 ∨ x = -1)
    (hz : column total (sampled (common W) (iterateRules rs W)) = (0,0)) :
    ∃ R ∈ rs, det (matrix R).1 (matrix R).2 = 0 := by
  have hg : 0 < common W := Nat.gcd_pos_of_pos_left _ ha
  have hw : aligned (common W) W := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hc : (sample (common W) W.1).length.Coprime (sample (common W) W.2).length := by
    rw [sample_length, sample_length]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hadd : ∀ a b, total (a ++ b) = total a + total b := by simp [total]
  rw [(sample_rules hg hw rs).2, column_rules rfl hadd] at hz
  obtain ⟨M,hm,hd⟩ := singular_of_zero hc (sample_sign hg hw.1 hs) (sample_sign hg hw.2 ht) hz
  obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨R,hr,hd⟩

#print axioms normalized_small
#print axioms signed_pair
#print axioms singular_of_zero
#print axioms cancel_both
#print axioms even_factor
#print axioms prime_bound
#print axioms singular_gap
#print axioms prime_support
#print axioms power_divides
#print axioms sample_sign
#print axioms test_of_ap
#print axioms word_gap
#print axioms word_singular

end Towers.Gap
