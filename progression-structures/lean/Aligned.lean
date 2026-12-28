import PrimeChain

/-!
# The two-word obstruction conditional on the fixed-prime aligned-block theorem

The external hypothesis of `two_words` is `AlignedInput x`. It is the
qualitative consequence of the aligned-block estimate needed here. The
lengths may grow along a subsequence. Tile boundaries need not agree
between levels. The square-root bound uses squared integer inequalities.
-/

namespace Towers.Obstruction
open Width Gap Tiling Chain

/-- Every finite initial part of a tail can be extended to whole tiles. -/
def Tail (x : ℕ → ℤ) (W : Words) : Prop :=
  ∃ a, ∀ N : ℕ, ∃ p : List Bool, N ≤ p.length ∧
    readTiles W p = readAP x 1 a (readTiles W p).length

def SquareCap (x : ℕ → ℤ) (C : ℕ) : Prop :=
  ∀ q, 0 < q → ∀ a n, (readAP x q a n).sum.natAbs ^ 2 ≤ C*q

/-- Under a square-root bound, the number of distinct consecutive aligned
blocks tends to infinity along integers with prime factors bounded by L,
uniformly in the starting point. The list of proposed blocks may have
arbitrary entries and repetitions. -/
def AlignedInput (x : ℕ → ℤ) : Prop :=
  ∀ C, SquareCap x C → ∀ L K : ℕ, ∃ N, ∀ q, N < q → Smooth L q →
    ∀ (a : ℕ) (blocks : List Word), blocks.length ≤ K →
      ∃ j : ℕ, readAP x 1 (a + j*q) q ∉ blocks

def cut (q j : ℕ) (w : Word) : Word := (w.drop (j*q)).take q

def pieces (q : ℕ) (w : Word) : List Word :=
  (List.range (w.length/q)).map (fun j => cut q j w)

theorem cut_read (x : ℕ → ℤ) (a q j n : ℕ) (h : j*q + q ≤ n) :
    cut q j (readAP x 1 a n) = readAP x 1 (a + j*q) q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cut
  rw [Nat.add_assoc,read_add, Nat.mul_one,read_add x 1 (a+j*q) q k]
  have hd (r : Word) : (readAP x 1 a (j*q) ++ r).drop (j*q) = r := by
    simpa only [read_length] using List.drop_left (l₁ := readAP x 1 a (j*q)) (l₂ := r)
  rw [hd]
  simpa only [read_length] using
    List.take_left (l₁ := readAP x 1 (a+j*q) q) (l₂ := readAP x 1 (a+j*q+q*1) k)

theorem cut_first {q j : ℕ} {u v : Word} (h : j*q + q ≤ u.length) :
    cut q j (u ++ v) = cut q j u := by
  unfold cut
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem cut_later {q j : ℕ} {u v : Word} (h : u.length ≤ j*q) (hd : q ∣ u.length) :
    cut q j (u ++ v) = cut q (j-u.length/q) v := by
  unfold cut
  rw [List.drop_append,Nat.sub_mul,Nat.div_mul_cancel hd,List.drop_eq_nil_of_le h,List.nil_append]

theorem cut_tiles {W : Words} {q : ℕ} (hq : 0 < q) (ha : aligned q W)
    (p : List Bool) (j : ℕ) (h : j*q + q ≤ (readTiles W p).length) :
    cut q j (readTiles W p) ∈ pieces q W.1 ++ pieces q W.2 := by
  rw [block_map] at h ⊢
  induction p generalizing j with
  | nil => simp at h; omega
  | cons i p ih =>
    rw [List.flatMap_cons] at h ⊢
    rw [List.length_append] at h
    have hd : q ∣ (tile W i).length := by
      cases i
      · exact ha.1
      · exact ha.2
    by_cases hj : j < (tile W i).length / q
    · have hh := Nat.mul_le_mul_right q (show j+1 ≤ (tile W i).length / q from hj)
      rw [Nat.div_mul_cancel hd,Nat.succ_mul] at hh
      rw [cut_first hh]
      have hm : cut q j (tile W i) ∈ pieces q (tile W i) :=
        List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      apply List.mem_append.mpr
      cases i
      · exact Or.inl hm
      · exact Or.inr hm
    · have hh := Nat.mul_le_mul_right q (Nat.le_of_not_gt hj)
      rw [Nat.div_mul_cancel hd] at hh
      rw [cut_later hh hd]
      apply ih
      rw [Nat.sub_mul,Nat.div_mul_cancel hd]
      omega

theorem tail_blocks {x : ℕ → ℤ} {W : Words} {q B : ℕ}
    (ht : Tail x W) (hw : ∀ i, 0 < (tile W i).length)
    (hq : 0 < q) (ha : aligned q W) (hb : ∀ i, (tile W i).length/q ≤ B) :
    ∃ a, ∃ blocks : List Word, blocks.length ≤ 2*B ∧
      ∀ j, readAP x 1 (a+j*q) q ∈ blocks := by
  obtain ⟨a,h⟩ := ht
  refine ⟨a,pieces q W.1 ++ pieces q W.2,?_,?_⟩
  · simp only [pieces,List.length_append,List.length_map,List.length_range]
    rw [two_mul]
    exact Nat.add_le_add (hb false) (hb true)
  intro j
  obtain ⟨p,hp,he⟩ := h (j*q+q)
  have hl (l : List Bool) : l.length ≤ (readTiles W l).length := by
    rw [block_map]
    induction l with
    | nil => simp
    | cons i l ih =>
      have := hw i
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hlen := hp.trans (hl p)
  have hmem := cut_tiles hq ha p j hlen
  rw [he,cut_read x a q j _ hlen] at hmem
  exact hmem

theorem cap_of_square {x : ℕ → ℤ} {C : ℕ} (h : SquareCap x C) : Cap x (fun q => C*q) := by
  intro q hq a n
  have hh (k : ℕ) : k ≤ k^2 := by
    rw [pow_two]
    cases k with
    | zero => simp
    | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  exact (hh _).trans (h q hq a n)

/-- Every finite proposed multiplier fails on a single progression. -/
theorem two_words {x : ℕ → ℤ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}
    (F : Family x W R B) (ht : ∀ n, Tail x (W n)) (input : AlignedInput x) :
    ∀ C : ℕ, ∃ q, 0 < q ∧ ∃ a n, C*q < (readAP x q a n).sum.natAbs ^ 2 := by
  intro C
  by_contra! hn
  have h : SquareCap x C := hn
  have hc (n : ℕ) : Covered x (W n) := by
    obtain ⟨a,ha⟩ := ht n
    intro N
    obtain ⟨p,hp,he⟩ := ha N
    exact ⟨p,hp,a,he⟩
  obtain ⟨L,hl⟩ := prime_chain F (cap_of_square h) hc
  obtain ⟨N,hN⟩ := input C h L (2*B)
  obtain ⟨m,hg,hs,hb⟩ := hl N
  have hp : 0 < common (W m) := by omega
  have ha : aligned (common (W m)) (W m) := ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  obtain ⟨a,l,hh,he⟩ := tail_blocks (ht m) (F.nonempty m) hp ha hb
  obtain ⟨j,hj⟩ := hN _ hg hs a l hh
  exact hj (he j)

end Towers.Obstruction

#print axioms Towers.Obstruction.cut_read
#print axioms Towers.Obstruction.cut_first
#print axioms Towers.Obstruction.cut_later
#print axioms Towers.Obstruction.cut_tiles
#print axioms Towers.Obstruction.tail_blocks
#print axioms Towers.Obstruction.cap_of_square
#print axioms Towers.Obstruction.two_words
