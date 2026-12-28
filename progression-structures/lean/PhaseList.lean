import Mathlib.Tactic

/-! # Controlling possible dyadic phases with missing walk parities -/

namespace PhaseList
open Finset

/-- Some positive multiple of every nonzero phase shift is an odd
multiple of the half period. -/
theorem hit (n s : ℕ) (hs : 0 < s) (hu : s < 2 * 2^n) :
    ∃ t k : ℕ, t*s = (2*k+1)*2^n := by
  induction n generalizing s with
  | zero =>
    have : s = 1 := by simpa using (show s = 1 from by simp at hu; omega)
    exact ⟨1,0,by simp [this]⟩
  | succ n ih =>
    by_cases h : s%2 = 0
    · rw [pow_succ] at hu
      obtain ⟨t,k,he⟩ := ih (s/2) (by omega) (by omega)
      refine ⟨t,k,?_⟩
      rw [pow_succ,← mul_assoc (2*k+1),← he, mul_assoc]
      congr 1
      omega
    · refine ⟨2^(n+1),s/2,?_⟩
      rw [show 2*(s/2)+1 = s by omega, mul_comm]

def Anti (d : ℕ) (b : ℕ → Bool) : Prop := ∀ i, b (i+d) = !(b i)

theorem repeat_pair {d : ℕ} {b : ℕ → Bool} (hb : Anti d b) (a k : ℕ) :
    b (a+(2*k+1)*d) = !(b a) := by
  induction k with
  | zero => simpa using hb a
  | succ k ih =>
    rw [show a+(2*(k+1)+1)*d = a+(2*k+1)*d+d+d by ring, hb, hb, Bool.not_not, ih]

/-- Agreement in the first d positions of a congruence class implies
agreement in that entire class, by simultaneous complementation. -/
theorem extend {d m : ℕ} {b : ℕ → Bool} (hd : 0 < d) (hm : m ∣ d)
    (hb : Anti d b) (a c r : ℕ)
    (localEq : ∀ i < d, i%m = r → b (a+i) = b (c+i)) :
    ∀ i, i%m = r → b (a+i) = b (c+i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i < d
    · exact localEq i h hi
    have hi' : (i-d)%m = r := by
      rw [← hi]
      have hx := Nat.add_mod_right (i-d) m
      obtain ⟨j,hj⟩ := hm
      have hz : i = (i-d) + j*m := by rw [mul_comm j,← hj]; omega
      exact (Nat.add_mul_mod_self_right (i-d) j m).symm.trans (by rw [← hz])
    have ht (s : ℕ) : b (s+i) = !(b (s+(i-d))) := by
      rw [← hb,add_assoc,Nat.sub_add_cancel (by omega : d ≤ i)]
    rw [ht a, ht c, ih (i-d) (by omega) hi']


def errors (d : ℕ) (b w : ℕ → Bool) (a : ℕ) : Finset ℕ :=
  (range d).filter (fun i => b (a+i) ≠ w i)

theorem separate {n m e : ℕ} {b : ℕ → Bool} (w : ℕ → Bool)
    (hb : Anti (2^n) b) (hm : m ∣ 2^n) (he : 2*e < m)
    (a c : ℕ) (hac : a < c) (hc : c < 2*2^n)
    (ha₀ : (errors (2^n) b w a).card ≤ e)
    (hc₀ : (errors (2^n) b w c).card ≤ e) :
    a%m ≠ c%m := by
  intro h
  let bad := errors (2^n) b w a ∪ errors (2^n) b w c
  let seen := bad.image (fun i => i%m)
  have hlt : seen.card < (range m).card := by
    rw [card_range]
    have h₁ : bad.card ≤ e+e := le_trans (card_union_le _ _) (Nat.add_le_add ha₀ hc₀)
    exact (card_image_le.trans h₁).trans_lt (by omega)
  obtain ⟨r,hr,hmiss⟩ := exists_mem_notMem_of_card_lt_card hlt
  have localEq : ∀ i < 2^n, i%m = r → b (a+i) = b (c+i) := by
    intro i hi hir
    have hnot : i ∉ bad := fun hbad => hmiss (mem_image.mpr ⟨i,hbad,hir⟩)
    simp [bad,errors,hi] at hnot
    exact hnot.1.trans hnot.2.symm
  have eq := extend (by positivity) hm hb a c r localEq
  obtain ⟨t,k,hk⟩ := hit n (c-a) (by omega) (by omega)
  have hm' : m ∣ c-a := by
    have e₁ := Nat.mod_add_div a m
    have e₂ := Nat.mod_add_div c m
    refine ⟨c/m-a/m,?_⟩
    rw [Nat.mul_sub]
    omega
  have reach (j : ℕ) : b (a+r+j*(c-a)) = b (a+r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hmod : (r+j*(c-a))%m = r := by
        obtain ⟨u,hu⟩ := hm'
        rw [hu, ← mul_assoc, mul_comm j m, mul_assoc, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (mem_range.mp hr)
      rw [show a+r+(j+1)*(c-a) = c+(r+j*(c-a)) by rw [Nat.succ_mul]; omega,
          ← eq _ hmod,← add_assoc,ih]
  have q := reach t
  rw [hk,repeat_pair hb] at q
  cases hf : b (a+r) <;> simp [hf] at q


theorem possible {n m e : ℕ} {b : ℕ → Bool} (w : ℕ → Bool)
    (hb : Anti (2^n) b) (hm : m ∣ 2^n) (he : 2*e < m)
    (A : Finset ℕ) (hle : ∀ a ∈ A, a < 2*2^n)
    (herr : ∀ a ∈ A, (errors (2^n) b w a).card ≤ e) : A.card ≤ m := by
  have inj : Set.InjOn (fun a => a%m) A := by
    intro a ha c hc h
    rcases lt_trichotomy a c with h₁|h₁|h₁
    · exact False.elim (separate w hb hm he a c h₁ (hle c hc) (herr a ha) (herr c hc) h)
    · exact h₁
    · exact False.elim (separate w hb hm he c a h₁ (hle a ha) (herr c hc) (herr a ha) h.symm)
  have sub : A.image (fun a => a%m) ⊆ range m := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have h := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at h

theorem phase_list {n e : ℕ} {b : ℕ → Bool} (w : ℕ → Bool) (hb : Anti (2^n) b)
    (A : Finset ℕ) (hle : ∀ a ∈ A, a < 2*2^n)
    (herr : ∀ a ∈ A, (errors (2^n) b w a).card ≤ e) : A.card ≤ 1+4*e := by
  by_cases h : 2^n ≤ 2*e
  · have hh : A ⊆ range (2*2^n) := fun a ha => mem_range.mpr (hle a ha)
    have hl := card_le_card hh
    rw [card_range] at hl
    omega
  let P : ℕ → Prop := fun j => 2*e < 2^j
  have hex : ∃ j, P j := ⟨n,by unfold P;omega⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex (by unfold P;omega)
  have h₂ : 2*e < 2^j := Nat.find_spec hex
  have h₃ : 2^j ≤ 1+4*e := by
    by_cases hz : j=0
    · simp [hz]
    have hn := Nat.find_min hex (show j-1 < j by omega)
    change ¬ 2*e < 2^(j-1) at hn
    rw [show j = j-1+1 by omega, pow_succ]
    omega
  exact (possible w hb (pow_dvd_pow 2 hj) h₂ A hle herr).trans h₃

#print axioms hit
#print axioms repeat_pair
#print axioms extend
#print axioms separate
#print axioms possible
#print axioms phase_list

end PhaseList
