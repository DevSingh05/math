import Mathlib.Tactic

/-! Opposite tile pairs in the proof of the reserve lemma.
Their orientations are allowed to be arbitrary integers. An arbitrary
background accounts for all positions outside the chosen pairs. -/
namespace TileReserve
open Finset

def pairSign (w : ℕ → ℤ) (Q j : ℕ) : ℤ :=
  if j < Q then w j else -w (j-Q)

def vector (w : ℕ → ℤ) (Q d base i r : ℕ) : ℤ :=
  ∑ j ∈ range (2*Q),
    if (base + (2*Q*i + j)) % d = r then pairSign w Q j else 0

def marker (Q d base i : ℕ) := (base + (2*Q*i + Q)) % d

theorem unique_position {Q d j : ℕ} (hd : Q < d) (hj : j < 2*Q)
    (e : j ≡ Q [MOD d]) : j = Q := by
  by_cases h : j < d
  · exact e.eq_of_lt_of_lt h hd
  · change j % d = Q % d at e
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ j), Nat.mod_eq_of_lt (by omega : j-d < d),
      Nat.mod_eq_of_lt hd] at e
    omega

theorem read_marker (w : ℕ → ℤ) {Q d : ℕ} (hq : 0 < Q) (hd : Q < d)
    (base i : ℕ) : vector w Q d base i (marker Q d base i) = -w 0 := by
  unfold vector marker
  rw [sum_eq_single Q]
  · simp [pairSign]
  · intro j hj hne
    apply if_neg
    intro he
    apply hne
    exact unique_position hd (mem_range.mp hj)
      (Nat.ModEq.add_left_cancel' (2*Q*i) (Nat.ModEq.add_left_cancel' base he))
  · simp only [mem_range]
    omega

theorem periodic (w : ℕ → ℤ) (Q d base i a r : ℕ) :
    vector w Q d base (i+d*a) r = vector w Q d base i r := by
  have e : i+d*a ≡ i [MOD d] := Nat.add_mul_mod_self_left i d a
  unfold vector
  refine sum_congr rfl fun j _ => ?_
  rw [show (base + (2*Q*(i+d*a) + j)) % d = (base + (2*Q*i + j)) % d from
    ((e.mul_left (2*Q)).add_right j).add_left base]

theorem below {Q t d i j : ℕ} (hd : 2*Q*t ≤ d) (hi : i < t)
    (hj : j < 2*Q) : 2*Q*i + j < d := by
  have step := Nat.mul_le_mul_left (2*Q) hi
  rw [Nat.mul_succ] at step
  omega

theorem in_order {Q i k j l : ℕ} (hi : i < k) (hj : j < 2*Q) :
    2*Q*i + j < 2*Q*k + l := by
  have step := Nat.mul_le_mul_left (2*Q) hi
  rw [Nat.mul_succ] at step
  omega

theorem separate {Q t d : ℕ} (hd : 2*Q*t ≤ d) (base : ℕ) (i k : Fin t)
    {j l : ℕ} (hj : j < 2*Q) (hl : l < 2*Q)
    (e : (base + (2*Q*i.val + j)) % d = (base + (2*Q*k.val + l)) % d) : i = k := by
  have h := (Nat.ModEq.add_left_cancel' base e).eq_of_lt_of_lt
    (below hd i.isLt hj) (below hd k.isLt hl)
  apply Fin.ext
  rcases lt_trichotomy i.val k.val with hi | hi | hi
  · exact ((in_order (l := l) hi hj).ne h).elim
  · exact hi
  · exact ((in_order (l := j) hi hl).ne h.symm).elim

theorem other_marker (w : ℕ → ℤ) {Q t d : ℕ} (hq : 0 < Q) (hd : 2*Q*t ≤ d)
    (base : ℕ) (i k : Fin t) (hne : i ≠ k) :
    vector w Q d base i.val (marker Q d base k.val) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  exact if_neg fun he => hne (separate hd base i k (mem_range.mp hj)
    (l := Q) (by omega) he)

def output {t : ℕ} (w b : ℕ → ℤ) (Q d base : ℕ) (s : Fin t → ℤ) (r : ℕ) : ℤ :=
  b r + ∑ i : Fin t, s i * vector w Q d base i.val r

theorem decode (w b : ℕ → ℤ) {Q t d : ℕ} (hq : 0 < Q) (hd : 2*Q*t ≤ d)
    (base : ℕ) (s : Fin t → ℤ) (i : Fin t) :
    output w b Q d base s (marker Q d base i.val) =
      b (marker Q d base i.val) + s i * -w 0 := by
  have hs := below hd i.isLt (j := Q) (by omega)
  unfold output
  rw [sum_eq_single i]
  · rw [read_marker w hq (by omega)]
  · intro k _ he
    rw [other_marker w hq hd base k i he, mul_zero]
  · simp

theorem injective (w b : ℕ → ℤ) (hw : w 0 ≠ 0) {Q t d : ℕ}
    (hq : 0 < Q) (hd : 2*Q*t ≤ d) (base : ℕ) :
    Function.Injective (output (t := t) w b Q d base) := by
  intro s s' he
  funext i
  have h := congrFun he (marker Q d base i.val)
  rw [decode w b hq hd, decode w b hq hd] at h
  exact mul_right_cancel₀ (neg_ne_zero.mpr hw) (add_left_cancel h)

def spaced {t : ℕ} (w b : ℕ → ℤ) (Q d base : ℕ) (s : Fin t → ℤ) (r : ℕ) : ℤ :=
  b r + ∑ i : Fin t, s i * vector w Q d base (d*i.val) r

theorem compress (w b : ℕ → ℤ) {t : ℕ} (Q d base : ℕ)
    (s : Fin t → ℤ) (r : ℕ) :
    spaced w b Q d base s r = b r + (∑ i, s i) * vector w Q d base 0 r := by
  unfold spaced
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e := periodic w Q d base 0 i.val r
  rw [zero_add] at e
  rw [e]

theorem unique_sum (w b : ℕ → ℤ) (hw : w 0 ≠ 0) {Q t d : ℕ}
    (hq : 0 < Q) (hd : Q < d) (base : ℕ) (s s' : Fin t → ℤ)
    (he : spaced w b Q d base s = spaced w b Q d base s') :
    ∑ i, s i = ∑ i, s' i := by
  have h := congrFun he (marker Q d base 0)
  rw [compress, compress, read_marker w hq hd] at h
  exact mul_right_cancel₀ (neg_ne_zero.mpr hw) (add_left_cancel h)

#print axioms unique_position
#print axioms read_marker
#print axioms periodic
#print axioms below
#print axioms in_order
#print axioms separate
#print axioms other_marker
#print axioms decode
#print axioms injective
#print axioms compress
#print axioms unique_sum
def orient {t : ℕ} (s : Finset (Fin t)) (i : Fin t) : ℤ :=
  2 * (if i ∈ s then 1 else 0) - 1

theorem signs {t : ℕ} (s : Finset (Fin t)) (i : Fin t) :
    orient s i = 1 ∨ orient s i = -1 := by
  unfold orient
  split_ifs <;> norm_num

theorem count_signs {t : ℕ} (s : Finset (Fin t)) :
    ∑ i, orient s i = 2 * s.card - (t : ℤ) := by
  simp only [orient,sum_sub_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem large_count (w b : ℕ → ℤ) (hw : w 0 ≠ 0) {Q t d : ℕ}
    (hq : 0 < Q) (hd : 2*Q*t ≤ d) (base : ℕ)
    (A : Finset (Finset (Fin t)))
    (fail : ∀ s ∈ A, output w b Q d base (orient s) = 0) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs u hu
  have e := injective w b hw hq hd base ((fail s hs).trans (fail u hu).symm)
  ext i
  have z := congrFun e i
  by_cases h : i ∈ s <;> by_cases k : i ∈ u <;> simp [orient,h,k] at z ⊢

theorem small_count (w b : ℕ → ℤ) (hw : w 0 ≠ 0) {Q t d : ℕ}
    (hq : 0 < Q) (hd : Q < d) (base : ℕ)
    (A : Finset (Finset (Fin t)))
    (fail : ∀ s ∈ A, spaced w b Q d base (orient s) = 0) :
    A.card ≤ t.choose (t/2) := by
  by_cases h : A.Nonempty
  · obtain ⟨s,hs⟩ := h
    have hsub : A ⊆ powersetCard s.card (univ : Finset (Fin t)) := by
      intro u hu
      have he := unique_sum w b hw hq hd base (orient s) (orient u)
        ((fail s hs).trans (fail u hu).symm)
      rw [count_signs,count_signs] at he
      exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
    have hc := card_le_card hsub
    rw [card_powersetCard,card_univ,Fintype.card_fin] at hc
    exact hc.trans (Nat.choose_le_middle _ _)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

#print axioms signs
#print axioms count_signs
#print axioms large_count
#print axioms small_count
end TileReserve
