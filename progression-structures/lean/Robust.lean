import Finite

/-! # Positive Hamming distance from finite capped words

Every signing of a finite interval can be extended beyond the interval
arbitrarily. No cap is imposed on the extension. The conclusion of
`robust` holds for every concatenation from every sufficiently high level.
-/

namespace Towers.Finite
open Width Gap Chain Tiling Obstruction

def errors (x : ℕ → ℤ) (a : ℕ) : Word → ℕ
  | [] => 0
  | z::w => (if z = x a then 0 else 1) + errors x (a+1) w

theorem exact_copy (x : ℕ → ℤ) (a : ℕ) (w : Word) (h : errors x a w = 0) :
    w = readAP x 1 a w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons z w ih =>
    rw [errors] at h
    have he : z = x a := by
      by_contra hn
      rw [if_neg hn] at h
      omega
    rw [List.length_cons,readAP,List.cons.injEq]
    exact ⟨he,ih _ (by omega)⟩

theorem errors_add (x : ℕ → ℤ) (a : ℕ) (u v : Word) :
    errors x a (u ++ v) = errors x a u + errors x (a+u.length) v := by
  induction u generalizing a with
  | nil => simp [errors]
  | cons z u ih =>
    rw [List.cons_append,errors,ih,errors,List.length_cons,
      show a + 1 + u.length = a + (u.length+1) by omega,Nat.add_assoc]

theorem shift (x : ℕ → ℤ) (a q b n : ℕ) :
    readAP (fun j => x (a+j)) q b n = readAP x q (a+b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [readAP,readAP,ih,Nat.add_assoc]

theorem one_error {x : ℕ → ℤ} {C a len : ℕ} {W : ℕ → Words} {N : ℕ}
    (blocked : ∀ y, Sign y → ¬ Witness W C N y)
    (m : ℕ) (hm : N ≤ m) (i : Bool) (hi : N ≤ (tile (W m) i).length)
    (hs : Sign x) (hw : Window x C len) (ha : a+(tile (W m) i).length ≤ len) :
    1 ≤ errors x a (tile (W m) i) := by
  by_contra! he
  let y := fun j => x (a+j)
  apply blocked y (fun j => hs (a+j))
  refine ⟨m,hm,i,hi,?_,?_⟩
  · unfold y
    rw [shift,Nat.add_zero]
    exact exact_copy x a _ (by omega)
  intro q hq b n hn
  unfold y
  rw [shift]
  exact hw q hq _ n (by omega)

theorem per_tile {x : ℕ → ℤ} {C len : ℕ} {W : ℕ → Words} {N : ℕ}
    (blocked : ∀ y, Sign y → ¬ Witness W C N y)
    (m : ℕ) (hm : N ≤ m) (hl : ∀ i, N ≤ (tile (W m) i).length)
    (hs : Sign x) (hw : Window x C len)
    (p : List Bool) (a : ℕ) (ha : a+(p.flatMap (tile (W m))).length ≤ len) :
    p.length ≤ errors x a (p.flatMap (tile (W m))) := by
  induction p generalizing a with
  | nil => exact Nat.zero_le _
  | cons i p ih =>
    rw [List.flatMap_cons,List.length_append] at ha
    have he := one_error (a := a) blocked m hm i (hl i) hs hw (by omega)
    have ht := ih (a+(tile (W m) i).length) (by omega)
    rw [List.length_cons,List.flatMap_cons,errors_add]
    omega

/-- There is a fixed positive relative distance 1/L, uniform over all
finite concatenations of high-level words and all finite windows
satisfying the squared discrepancy cap. -/
theorem robust {z : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}
    (F : Family z W R B) (input : ∀ x, Sign x → AlignedInput x) (C : ℕ) :
    ∃ H L : ℕ, 0 < L ∧ ∀ m, H ≤ m → ∀ (p : List Bool) (x : ℕ → ℤ),
      Sign x → Window x C (readTiles (W m) p).length →
      (readTiles (W m) p).length ≤ errors x 0 (readTiles (W m) p) * L := by
  obtain ⟨N,hN⟩ := finite_obstruction F input C
  obtain ⟨H,hH,hL⟩ := F.grow N N
  let L := (tile (W H) false).length + (tile (W H) true).length
  refine ⟨H,L,Nat.add_pos_left (F.nonempty H false) _,?_⟩
  intro m hm p x hs hw
  obtain ⟨t,ht⟩ := compose (builds W R F.step H m hm) p
  rw [ht] at hw ⊢
  have he := per_tile hN H hH.le (fun i => (hL i).le) hs hw t 0 (by simp)
  exact (length_bound (tile (W H)) t).trans (Nat.mul_le_mul_right L he)

end Towers.Finite

#print axioms Towers.Finite.exact_copy
#print axioms Towers.Finite.errors_add
#print axioms Towers.Finite.shift
#print axioms Towers.Finite.one_error
#print axioms Towers.Finite.per_tile
#print axioms Towers.Finite.robust
