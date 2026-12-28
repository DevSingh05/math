import Aligned

/-! # A finite obstruction from the fixed-prime aligned-block input

For a fixed hierarchy and proposed multiplier there is a uniform cutoff.
Each tile sufficiently high and sufficiently long already violates the
proposed bound, even when restricted to a single finite interval.
-/

namespace Towers.Finite
open Width Gap Chain Tiling Obstruction

def Sign (x : ℕ → ℤ) : Prop := ∀ i, (x i).natAbs = 1

def Agree (x y : ℕ → ℤ) (k : ℕ) : Prop := ∀ i < k, x i = y i

def Good (P : ℕ → (ℕ → ℤ) → Prop) (k : ℕ) (y : ℕ → ℤ) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ ∃ x, Sign x ∧ P n x ∧ Agree y x k

/-- At least one of the two possible next signs preserves extendibility. -/
theorem next_bit {P : ℕ → (ℕ → ℤ) → Prop} {k : ℕ} {y : ℕ → ℤ}
    (h : Good P k y) :
    ∃ z, Good P (k+1) z ∧ Agree z y k := by
  let ok (b : ℤ) := ∀ N, ∃ n, N ≤ n ∧ ∃ x, Sign x ∧ P n x ∧ Agree y x k ∧ x k = b
  have hbit : ok 1 ∨ ok (-1) := by
    by_contra! he
    obtain ⟨h₁,h₂⟩ := he
    unfold ok at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    obtain ⟨n,hn,x,hs,hp,ha⟩ := h (A+B)
    have ht := hs k
    have h₃ := hA n (by omega) x hs hp ha
    have h₄ := hB n (by omega) x hs hp ha
    omega
  have hb : ∃ b, ok b := hbit.elim (fun he => ⟨1,he⟩) (fun he => ⟨-1,he⟩)
  obtain ⟨b,ht⟩ := hb
  refine ⟨fun i => if i = k then b else y i,?_,?_⟩
  · intro N
    obtain ⟨n,hn,x,hs,hp,ha,hx⟩ := ht N
    refine ⟨n,hn,x,hs,hp,?_⟩
    intro i hi
    dsimp
    split
    · subst i; exact hx.symm
    · exact ha i (by omega)
  · intro i hi
    exact if_neg (by omega)

theorem diagonal {P : ℕ → (ℕ → ℤ) → Prop}
    (h : ∀ n, ∃ x, Sign x ∧ P n x) :
    ∃ y, Sign y ∧ ∀ k, Good P k y := by
  classical
  have start : Good P 0 (fun _ => 1) := by
    intro N
    obtain ⟨x,hs,hp⟩ := h N
    exact ⟨N,le_rfl,x,hs,hp,fun i hi => by omega⟩
  let A := fun k => {z : ℕ → ℤ // Good P k z}
  let step : ∀ k, A k → A (k+1) := fun _ z =>
    ⟨(next_bit z.property).choose,(next_bit z.property).choose_spec.1⟩
  let chain : ∀ k, A k := Nat.rec (motive:=A) ⟨_,start⟩ step
  let y := fun i => (chain (i+1)).val i
  have agree (k : ℕ) : Agree y (chain k).val k := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases he : i = k
      · subst i; rfl
      · have hl : i < k := by omega
        exact (ih i hl).trans (((next_bit (chain k).property).choose_spec.2) i hl).symm
  have hall (k : ℕ) : Good P k y := by
    intro N
    obtain ⟨n,hn,x,hs,hp,ha⟩ := (chain k).property N
    exact ⟨n,hn,x,hs,hp,fun i hi => (agree k i hi).trans (ha i hi)⟩
  refine ⟨y,?_,hall⟩
  intro i
  obtain ⟨n,hn,x,hs,_,ha⟩ := hall (i+1) 0
  rw [ha i (by omega)]
  exact hs i

theorem same_read {x y : ℕ → ℤ} {k : ℕ} (h : Agree x y k)
    (q a n : ℕ) (hq : 0 < q) (hl : a+n*q ≤ k) :
    readAP x q a n = readAP y q a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    rw [readAP,readAP,h a (by omega),ih (a+q) (by omega)]

/-- A finite window in a signing obeys the proposed bound.
The length convention here allows a final margin of q-1 unused sites. -/
def Window (x : ℕ → ℤ) (C len : ℕ) : Prop :=
  ∀ q, 0 < q → ∀ a n, a+n*q ≤ len → (readAP x q a n).sum.natAbs ^ 2 ≤ C*q

def Witness (W : ℕ → Words) (C N : ℕ) (x : ℕ → ℤ) : Prop :=
  ∃ m, N ≤ m ∧ ∃ i, N ≤ (tile (W m) i).length ∧
    tile (W m) i = readAP x 1 0 (tile (W m) i).length ∧ Window x C (tile (W m) i).length

theorem limit_cap {W : ℕ → Words} {C : ℕ} {y : ℕ → ℤ}
    (hy : ∀ k, Good (Witness W C) k y) : SquareCap y C := by
  intro q hq a n
  obtain ⟨N,hN,x,_,⟨m,_,i,hl,_,hw⟩,ha⟩ := hy (a+n*q) (a+n*q)
  rw [same_read ha q a n hq le_rfl]
  exact hw q hq a n (hN.trans hl)

theorem read_prefix {x : ℕ → ℤ} {w v : Word}
    (h : w ++ v = readAP x 1 0 (w ++ v).length) :
    w = readAP x 1 0 w.length := by
  rw [List.length_append] at h
  exact (read_split h).1

theorem limit_tail {z y : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B C : ℕ}
    (F : Family z W R B) (hy : ∀ k, Good (Witness W C) k y)
    (r : ℕ) : Tail y (W r) := by
  refine ⟨0,?_⟩
  intro l
  let L := (tile (W r) false).length + (tile (W r) true).length
  let k := l * L
  obtain ⟨N,hN,x,_,⟨m,hm,i,hl,he,_⟩,ha⟩ := hy k (k+r)
  obtain ⟨p,hp⟩ := builds W R F.step r m (by omega) i
  have hlong : l ≤ p.length := by
    have hh := length_bound (tile (W r)) p
    rw [← hp] at hh
    have hL : 0 < L := Nat.add_pos_left (F.nonempty r false) _
    by_contra! h
    have hu : p.length * L < k := Nat.mul_lt_mul_of_pos_right h hL
    unfold L at hu
    omega
  refine ⟨p.take l,by simp [hlong],?_⟩
  rw [block_map]
  have hsmall : ((p.take l).flatMap (tile (W r))).length ≤ k :=
    (length_bound _ _).trans (Nat.mul_le_mul_right L (by simp))
  rw [same_read ha 1 0 _ (by decide) (by simpa using hsmall)]
  have hs : tile (W m) i = (p.take l).flatMap (tile (W r)) ++
      (p.drop l).flatMap (tile (W r)) := by
    rw [← List.flatMap_append,List.take_append_drop,hp]
  rw [hs] at he
  exact read_prefix he

/-- No arbitrarily high, arbitrarily long single tiles can obey a fixed cap.
The only external hypothesis beyond the bounded substitution and growth
data is the aligned-block implication, applied to the limiting signing. -/
theorem finite_obstruction {z : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}
    (F : Family z W R B) (input : ∀ x, Sign x → AlignedInput x) (C : ℕ) :
    ∃ N, ∀ x, Sign x → ¬ Witness W C N x := by
  by_contra! h
  obtain ⟨y,hs,hy⟩ := diagonal h
  have Fy : Family y W R B := ⟨hs,F.step,F.nonempty,F.grow,F.bound⟩
  obtain ⟨q,hq,a,n,hn⟩ := two_words Fy (limit_tail F hy) (input y hs) C
  exact Nat.not_le_of_gt hn (limit_cap hy q hq a n)

end Towers.Finite

#print axioms Towers.Finite.next_bit
#print axioms Towers.Finite.diagonal
#print axioms Towers.Finite.same_read
#print axioms Towers.Finite.limit_cap
#print axioms Towers.Finite.read_prefix
#print axioms Towers.Finite.limit_tail
#print axioms Towers.Finite.finite_obstruction
