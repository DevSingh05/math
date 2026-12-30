import Mathlib.Tactic

/-! Arithmetic for the prime periods in Half. The physical lag is k*q
and Q is the old tile length. Both quotient choices are counted. -/
namespace Periods
open Finset

theorem only_one {a b T n : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ht : T ≤ a) (hu : T ≤ b) (hn : 0 < n) (hs : n < T*T)
    (h : a ∣ n) (h' : b ∣ n) : a = b := by
  by_contra e
  have d := ((Nat.coprime_primes ha hb).mpr e).mul_dvd_of_dvd_of_dvd h h'
  exact hs.not_ge ((Nat.mul_le_mul ht hu).trans (Nat.le_of_dvd hn d))

theorem second_indices {a b i j : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hne : a ≠ b) (hi : i < a*b) (hj : j < a*b)
    {u v : ℕ} (h : i+u ≡ j+u [MOD a]) (h' : i+v ≡ j+v [MOD b]) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm h'.symm (by omega)).symm
  have d := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.add_right_cancel' u h)
  have e := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.add_right_cancel' v h')
  have m := ((Nat.coprime_primes ha hb).mpr hne).mul_dvd_of_dvd_of_dvd d e
  exact ((Nat.modEq_iff_dvd' hle).mpr m).eq_of_lt_of_lt hi hj

theorem coincident {p Q x y u : ℕ}
    (hx : p ∣ x/Q+u) (hy : p ∣ y/Q+u)
    (h : x%Q = y%Q) : x ≡ y [MOD p] := by
  have he := (Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have t := (Nat.ModEq.add_right_cancel' u he).mul_left Q
  have e : x%Q ≡ y%Q [MOD p] := by rw [h]
  simpa only [Nat.mod_add_div] using e.add t

def hits (T p q Q u : ℕ) := (range T).filter (fun k => p ∣ k*q/Q+u)

theorem hits_le {T p q Q : ℕ} (hQ : 0 < Q) (hp : p.Prime)
    (ht : T ≤ p) (hd : ¬p ∣ q) (u : ℕ) : (hits T p q Q u).card ≤ Q := by
  refine le_trans (b := (range Q).card) ?_ (card_range Q).le
  refine card_le_card_of_injOn (fun k => k*q%Q)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hQ)) ?_
  intro a ha b hb h
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  have e := Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hd)
    (coincident da db h)
  exact e.eq_of_lt_of_lt ((mem_range.mp ha).trans_le ht) ((mem_range.mp hb).trans_le ht)

theorem count (s : Finset ℕ) {q Q T : ℕ} (hQ : 0 < Q)
    (hp : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ s, T ≤ p) :
    ((s.filter (fun p => ¬p ∣ q)).biUnion
      (fun p => hits T p q Q 0 ∪ hits T p q Q 1)).card ≤ s.card * (2*Q) := by
  let a := s.filter (fun p => ¬p ∣ q)
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ a, 2*Q := by
      apply sum_le_sum
      intro p h
      obtain ⟨hs,hd⟩ := mem_filter.mp h
      have h0 := hits_le hQ (hp p hs) (ht p hs) hd 0
      have h1 := hits_le hQ (hp p hs) (ht p hs) hd 1
      exact (card_union_le _ _).trans (by omega)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem removed (s : Finset ℕ) {q T : ℕ} (hq : 0 < q) (hs : q < T*T)
    (hp : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ s, T ≤ p) :
    (s.filter (fun p => p ∣ q)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨hb,h'⟩ := mem_filter.mp hb
  exact only_one (hp a ha) (hp b hb) (ht a ha) (ht b hb) hq hs h h'

theorem miss (s : Finset ℕ) (p : ℕ) (h : s.card < p) :
    ∃ r < p, ∀ t ∈ s, t % p ≠ r := by
  have less : (s.image (fun t => t%p)).card < (range p).card := by
    rw [card_range]
    exact card_image_le.trans_lt h
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨r,mem_range.mp hr,fun t ht e => hn (mem_image.mpr ⟨t,ht,e⟩)⟩

#print axioms only_one
#print axioms second_indices
#print axioms coincident
#print axioms hits_le
#print axioms count
#print axioms removed
#print axioms miss
end Periods
