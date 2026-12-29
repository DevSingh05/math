import Mathlib.Tactic

/-! Finite steps in the classification of odometers with countable cuts. -/
namespace ClockCuts

/-- Doubling the centred height avoids any divisibility assumption on the range. -/
theorem anti {x h h' : ℤ} (hx : x = 1 ∨ x = -1) (hh : h' = h + 2*x) :
    h' % 4 ≠ h % 4 := by
  rcases hx with hx|hx <;> omega

theorem vanishes {u v : ℤ} (hl : u = v) (hr : u = -v) : u = 0 := by omega

/-- A long stretch of zeroes and the change after d exclude every
    proper divisor of 2d as a period. -/
theorem exact_period {d L p : ℕ} (hL : 3*L < d)
    (f : ℕ → ℤ) (anti : ∀ i, f (i+d) ≠ f i)
    (zero : ∀ i, L ≤ i → i < d → f i = 0)
    (hp : 0 < p) (dv : p ∣ 2*d) (per : Function.Periodic f p) :
    p = 2*d := by
  have hlarge : d-L < p := by
    by_contra! h
    have hmod : d % p < p := Nat.mod_lt _ hp
    have hstep := per.nat_mul (d/p) (L+d%p)
    rw [Nat.cast_id, Nat.mul_comm (d/p) p, Nat.add_assoc, Nat.mod_add_div] at hstep
    exact anti L (by rw [hstep, zero (L+d%p) (by omega) (by omega),
                            zero L (by omega) (by omega)])
  obtain ⟨k,hk⟩ := dv
  by_cases h : 3 ≤ k
  · have hmul := Nat.mul_le_mul_left p h
    omega
  have h1 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h1 with rfl|rfl|rfl
  · simp at hk
    omega
  · simpa using hk.symm
  · have hpd : p = d := by omega
    subst p
    exact False.elim (anti 0 (per 0))

/-- The phase equation (p/c)v=1, reduced modulo the quotient p/c. -/
theorem no_root {q : ℕ} (hq : 0 < q) (v : ZMod q)
    (hv : (q : ZMod q) * v = 1) : q = 1 := by
  by_contra hn
  have h : (0 : ZMod q) = 1 := by simpa [ZMod.natCast_self] using hv
  have e := congrArg ZMod.val h
  have h1 : (1:ℕ) < q := by omega
  have hz : (0:ZMod q).val = 0 := by simp
  have ho : (1:ZMod q).val = 1 := by simpa using ZMod.val_natCast_of_lt h1
  omega

/-- If a finite set of shifts suffices to reach the chosen isolated
    phase, every discrepancy of the original pair lies in a translate
    of the negative of that finite set. -/
theorem finitely_many_changes {B : Type*} (phase : ℤ → B)
    (hinj : Function.Injective phase) (chosen : B) (dif : Set ℤ) (a : ℤ)
    (ha : phase a = chosen) (F : Finset ℤ)
    (cover : ∀ i ∈ dif, ∃ j ∈ F, phase (i+j) = chosen) : dif.Finite := by
  apply Set.Finite.subset (F.finite_toSet.image (fun j => a-j))
  intro i hi
  obtain ⟨j,hj,h⟩ := cover i hi
  have he := hinj (h.trans ha.symm)
  exact ⟨j,hj,by change a-j = i; omega⟩

/-- Compactness gives a finite list of possible return shifts to the
    relatively isolated phase. The open preimages are taken in the
    minimal space of marked triples. -/
theorem finite_return_list {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (U : ℤ → Set S) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ F : Finset ℤ, ∀ x, ∃ i ∈ F, x ∈ U i := by
  have hs : Set.univ ⊆ ⋃ i, U i := fun x _ => Set.mem_iUnion.mpr (hc x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U ho hs
  refine ⟨F, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  exact ⟨i, hi, hx⟩

/-- Every triple in the selected compact family has finite defect
    once an isolated phase is reachable by the partial shifts. -/
theorem finite_defect {S B : Type*} [TopologicalSpace S] [CompactSpace S]
    (U : ℤ → Set S) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (phase : ℤ → B) (hinj : Function.Injective phase) (chosen : B)
    (dif : Set ℤ) (shift : ℤ → S)
    (reach : ∀ i ∈ dif, ∀ j, shift i ∈ U j → phase (i+j) = chosen) :
    dif.Finite := by
  obtain ⟨F,hF⟩ := finite_return_list U ho hc
  by_cases h : dif.Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨j,_,hj⟩ := hF (shift a)
    refine finitely_many_changes phase hinj chosen dif (a+j) (reach a ha j hj) F ?_
    intro i hi
    obtain ⟨k,hk,hx⟩ := hF (shift i)
    exact ⟨k,hk,reach i hi k hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

/-- Translation by a mask reversing a fixed site balances the labels. -/
theorem masks {G : Type*} [Group G] [Fintype G] (χ : G → ℤ)
    (a : G) (flip : ∀ g, χ (a*g) = -χ g) : ∑ g, χ g = 0 := by
  have h : ∑ g, -χ g = ∑ g, χ g :=
    Fintype.sum_equiv (Equiv.mulLeft a) (fun g => -χ g) χ (fun g => (flip g).symm)
  rw [Finset.sum_neg_distrib] at h
  omega

/-- A whole layer of a balanced digit cancels when a residue is fixed. -/
theorem balanced_layer {I G : Type*} [Fintype I] [Fintype G] (y : I → ℤ)
    (χ : G → ℤ) (hc : ∑ g, χ g = 0) (keep : I → Prop) [DecidablePred keep] :
    ∑ i, ∑ g, (if keep i then y i * χ g else 0) = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases h : keep i <;> simp [h, ← Finset.mul_sum, hc]

/-- The only possible singularities of the coding in the construction. -/
theorem cut_range (p s a i r : ℕ) (hp : 0 < p) (hs : s < p)
    (ha : a ≤ r) (hi : i < (s+a)/p) :
    -(r:ℤ) ≤ (s:ℤ)-p*(i+1) ∧ (s:ℤ)-p*(i+1) ≤ -1 := by
  have hu := Nat.le_div_iff_mul_le hp |>.mp (show i+1 ≤ (s+a)/p by omega)
  have hl : p ≤ p*(i+1) := by nlinarith
  rw [Nat.mul_comm (i+1) p] at hu
  have hu' : (p:ℤ)*(i+1) ≤ (s:ℤ)+a := by exact_mod_cast hu
  have hl' : (p:ℤ) ≤ p*(i+1) := by exact_mod_cast hl
  omega
/-- Concatenating a digit vector with its complement fixes the parity
    of the digit sum as soon as all radices are even. -/
theorem complement_parity {ι : Type*} [Fintype ι] (b u : ι → ℕ)
    (even : ∀ a, b a % 2 = 0) (legal : ∀ a, u a < b a) :
    (∑ a, (u a + (b a - 1 - u a))) % 2 = Fintype.card ι % 2 := by
  have aux (s : Finset ι) : (∑ a ∈ s, (u a + (b a - 1 - u a))) % 2 = s.card % 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have := even a
      have := legal a
      omega
  exact aux Finset.univ

/-- The split into two digit blocks in the repeated-radix example. -/
theorem two_blocks {M j : ℕ} (lo : 1 ≤ j) (hi : j ≤ M) :
    j * (M-1) = (j-1)*M + (M-j) := by
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
  have := Nat.mul_le_mul_right M lo
  omega

end ClockCuts
#print axioms ClockCuts.anti
#print axioms ClockCuts.vanishes
#print axioms ClockCuts.exact_period
#print axioms ClockCuts.no_root
#print axioms ClockCuts.finitely_many_changes
#print axioms ClockCuts.finite_return_list
#print axioms ClockCuts.finite_defect
#print axioms ClockCuts.masks
#print axioms ClockCuts.balanced_layer
#print axioms ClockCuts.cut_range
#print axioms ClockCuts.complement_parity
#print axioms ClockCuts.two_blocks
