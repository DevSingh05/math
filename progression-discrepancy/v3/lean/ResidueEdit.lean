import Mathlib.Tactic
namespace ResidueEdit
open Finset

def lift (p u M r b : ℕ) (hc : Nat.Coprime (p^u) M) : ℕ :=
  (Nat.chineseRemainder hc b r).val

theorem other {p u M e : ℕ} (hp : p.Prime) (hc : Nat.Coprime (p^u) M)
    (he : e ∣ p^u * M) (hn : ¬ p ∣ e) (r b i : ℕ) :
    lift p u M r b hc + p*i ≡ r + p*i [MOD e] := by
  have hj : Nat.Coprime e (p^u) := Nat.Coprime.pow_right u (hp.coprime_iff_not_dvd.mpr hn).symm
  have hm := hj.dvd_of_dvd_mul_left he
  exact Nat.ModEq.add_right _ (Nat.ModEq.of_dvd hm (Nat.chineseRemainder hc b r).property.2)

theorem same {p u M q r b : ℕ} (hu : 0 < u) (hc : Nat.Coprime (p^u) M)
    (hne : ¬ r ≡ b [MOD p]) (i j : ℕ) :
    ¬ r + p*i ≡ lift p u M r b hc + p*j [MOD p*q] := by
  intro h
  have hm := Nat.ModEq.of_dvd (dvd_mul_right p q) h
  have hs : lift p u M r b hc ≡ b [MOD p] :=
    Nat.ModEq.of_dvd (dvd_pow_self _ hu.ne') (Nat.chineseRemainder hc b r).property.1
  have ht : r ≡ lift p u M r b hc [MOD p] := by simpa [Nat.ModEq] using hm
  exact hne (ht.trans hs)

theorem coherent {p u v M N : ℕ} (h : u ≤ v) (hm : M ∣ N)
    (hc : Nat.Coprime (p^u) M) (hc' : Nat.Coprime (p^v) N) (r b : ℕ) :
    lift p v N r b hc' ≡ lift p u M r b hc [MOD p^u * M] := by
  exact Nat.chineseRemainder_modEq_unique hc
    (Nat.ModEq.of_dvd (pow_dvd_pow p h) (Nat.chineseRemainder hc' b r).property.1)
    (Nat.ModEq.of_dvd hm (Nat.chineseRemainder hc' b r).property.2)


theorem count {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r a k : ℕ) :
    ((range k).filter (fun i => r+p*i ≡ a [MOD p*q])).card ≤ (k+q-1)/q := by
  let S := (range k).filter (fun i => r+p*i ≡ a [MOD p*q])
  have hinj : Set.InjOn (fun i => i/q) (S : Set ℕ) := by
    intro i hi j hj h
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have he : i ≡ j [MOD q] :=
      Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) eq)
    change i/q = j/q at h
    change i%q = j%q at he
    have hi' := Nat.mod_add_div i q
    rw [he,h,Nat.mod_add_div] at hi'
    exact hi'.symm
  have hsub : S.image (fun i => i/q) ⊆ range ((k+q-1)/q) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have h := mem_range.mp (mem_filter.mp hi).1
    rw [mem_range,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hq,Nat.add_mul,one_mul]
    have h₁ := Nat.div_mul_le_self i q
    omega
  simpa only [card_image_of_injOn hinj,card_range] using card_le_card hsub

end ResidueEdit
