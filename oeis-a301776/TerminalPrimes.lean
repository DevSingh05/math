import OMAStatements.S_oeis_a301776

/-! For every scale H below a Goldbach endpoint p, at least sqrt(H+1)
primes lie in its last 2H+1 integer positions. -/
namespace GoldbachEndpoint
open OMA.S_oeis_a301776

def terminalPrimes (p H : ℕ) : Finset ℕ :=
  (Finset.Icc (p-2*H) p).filter Nat.Prime

theorem many_terminal_primes {p H : ℕ} (hp : goldbachUpTo p) (h : H+1 < p) :
    H+1 ≤ (terminalPrimes p H).card ^ 2 := by
  let P := terminalPrimes p H
  let target := fun t : ℕ => 2*(p-t)
  have hinj : Set.InjOn target (Finset.range (H+1) : Set ℕ) := by
    intro a ha b hb eq
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    dsimp [target] at eq
    omega
  have hcover : (Finset.range (H+1)).image target ⊆
      (P ×ˢ P).image (fun v => v.1 + v.2) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    have ht' := Finset.mem_range.mp ht
    obtain ⟨q,r,hq,hr,hqp,hrp,hs⟩ := hp (target t) (by dsimp [target]; omega)
      (by dsimp [target]; omega) ⟨p-t,by dsimp [target]; omega⟩
    refine Finset.mem_image.mpr ⟨(q,r),Finset.mem_product.mpr ⟨?_,?_⟩,hs⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [target] at hs; omega,hqp⟩, hq⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [target] at hs; omega,hrp⟩, hr⟩
  calc
    H+1 = ((Finset.range (H+1)).image target).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ ((P ×ˢ P).image (fun v => v.1+v.2)).card := Finset.card_le_card hcover
    _ ≤ (P ×ˢ P).card := Finset.card_image_le
    _ = _ := by simp [P, pow_two]

#print axioms many_terminal_primes
end GoldbachEndpoint
