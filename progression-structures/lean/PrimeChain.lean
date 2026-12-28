import Covered

/-! # Consecutive singular levels and a fixed finite prime set

`prime_chain` is unconditional. It extracts arbitrarily large smooth common
divisors with at most B blocks in each of the two generating words.
-/
namespace Towers.Chain
open Gap Width Tiling

structure Family (x : ℕ → ℤ) (W : ℕ → Words) (R : ℕ → Rule) (B : ℕ) : Prop where
  sign : ∀ i, (x i).natAbs = 1
  step : ∀ n, W (n+1) = substitute (R n) (W n)
  nonempty : ∀ n i, 0 < (tile (W n) i).length
  grow : ∀ n L, ∃ m, n < m ∧ ∀ i, L < (tile (W m) i).length
  bound : ∀ n, (R n).1.length ≤ B ∧ (R n).2.length ≤ B

variable {x : ℕ → ℤ} {D : ℕ → ℕ} {W : ℕ → Words} {R : ℕ → Rule} {B : ℕ}

def Singular (r : Rule) : Prop := det (matrix r).1 (matrix r).2 = 0

theorem count_limit (p : List Bool) (hp : p.length ≤ B) : small B (counts p) := by
  have h : 0 ≤ (counts p).1 ∧ 0 ≤ (counts p).2 ∧ (counts p).1 + (counts p).2 = p.length := by
    clear hp
    induction p with
    | nil => simp [counts]
    | cons i p ih => cases i <;> simp only [counts,List.length_cons] <;> omega
  unfold small
  omega

theorem action (F : Family x W R B) (i : ℕ) :
    act (matrix (R i)) (column size (W i)) = column size (W (i+1)) := by
  have ha : ∀ a b, size (a ++ b) = size a + size b := by simp [size]
  rw [F.step]
  exact Prod.ext (column_tiles rfl ha _ (R i).1).symm (column_tiles rfl ha _ (R i).2).symm

theorem regular_segment (F : Family x W R B) (i j : ℕ) (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ¬ Singular (R k)) :
    ∃ rs, W j = iterateRules rs (W i) ∧ ∀ M ∈ rs.map matrix, regular B M := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨[],rfl,by simp⟩
  | succ j hj ih =>
    obtain ⟨rs,he,hr⟩ := ih (fun k hk hl => h k hk (by omega))
    have app (l : List Rule) (U : Words) :
        iterateRules (l ++ [R j]) U = substitute (R j) (iterateRules l U) := by
      induction l generalizing U with
      | nil => rfl
      | cons r l ih => rw [List.cons_append,iterateRules,ih,iterateRules]
    refine ⟨rs ++ [R j],by rw [app,← he,F.step],?_⟩
    intro M hm
    rw [List.map_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hr _ hm
    · have he' : M = matrix (R j) := by simpa using hm
      rw [he']
      exact ⟨count_limit _ (F.bound j).1,count_limit _ (F.bound j).2,h j hj (by omega)⟩

theorem consecutive (F : Family x W R B) (hd : Cap x D) (hc : ∀ n, Covered x (W n))
    (i j : ℕ) (hi : Singular (R i)) (hj : Singular (R j)) (hij : i < j)
    (h : ∀ k, i < k → k < j → ¬ Singular (R k)) :
    ∃ r, common (W (j+1)) = common (W (i+1)) * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2 := by
  obtain ⟨rs,he,hr⟩ := regular_segment F (i+1) j hij h
  have hnext : W (j+1) = substitute (R j) (iterateRules rs (W (i+1))) := by
    rw [F.step,he]
  let q := common (W (i+1))
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (F.nonempty (i+1) false)
  have ha : aligned q (W (i+1)) := ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  have ha' : aligned q (W (j+1)) := by
    rw [hnext]
    exact (sample_rule hq (sample_rules hq ha rs).1 _).1
  have hs (b : Bool) := signs (both_occur F.sign hd (F.nonempty (i+1)) (hc (i+1)) b) F.sign
  have htest := covered_test hd hq ha' (F.nonempty (j+1)) (hc (j+1))
  have hn := F.nonempty (j+1) false
  rw [hnext] at htest hn ⊢
  exact word_gap rs (R j) (count_limit _ (F.bound i).1) (count_limit _ (F.bound i).2) hi
    (action F i) (F.nonempty (i+1) false) (F.nonempty (i+1) true) (hs false) (hs true)
    hr (count_limit _ (F.bound j).1) hj hn htest

theorem small_output (F : Family x W R B) (i : ℕ) (hi : Singular (R i)) :
    ∀ b, (tile (W (i+1)) b).length / common (W (i+1)) ≤ B := by
  let U := W (i+1)
  let q := common U
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (F.nonempty (i+1) false)
  have ha : aligned q U := ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  have hp := Nat.div_pos (Nat.le_of_dvd (F.nonempty (i+1) false) ha.1) hq
  have ht := Nat.div_pos (Nat.le_of_dvd (F.nonempty (i+1) true) ha.2) hq
  have hl : act (matrix (R i)) (column size (W i)) =
      ((q : ℤ) * ↑(U.1.length/q),(q : ℤ) * ↑(U.2.length/q)) := by
    rw [action F,← Int.natCast_mul,← Int.natCast_mul,Nat.mul_div_cancel' ha.1,Nat.mul_div_cancel' ha.2]
    rfl
  have h := normalized_small hp ht hq (Nat.coprime_div_gcd_div_gcd hq)
    (count_limit _ (F.bound i).1) (count_limit _ (F.bound i).2) hi hl
  simp only [small,Int.natAbs_natCast] at h
  rintro (_|_)
  · exact h.1
  · exact h.2

theorem enumerate {P : ℕ → Prop} (h : ∀ n, ∃ j, n ≤ j ∧ P j) :
    ∃ t : ℕ → ℕ, (∀ i, P (t i)) ∧ ∀ i, t i < t (i+1) ∧
      ∀ k, t i < k → k < t (i+1) → ¬ P k := by
  classical
  let t : ℕ → ℕ := Nat.rec (Nat.find (h 0)) (fun _ j => Nat.find (h (j+1)))
  refine ⟨t,?_,?_⟩
  · rintro (_|i)
    · exact (Nat.find_spec (h 0)).2
    · exact (Nat.find_spec (h (t i + 1))).2
  · intro i
    refine ⟨(Nat.find_spec (h (t i+1))).1,?_⟩
    intro k hk hk' hp
    exact Nat.find_min (h (t i+1)) hk' ⟨hk,hp⟩

def Smooth (L q : ℕ) : Prop := ∀ e : ℕ, e.Prime → e ∣ q → e ≤ L

theorem prime_chain (F : Family x W R B) (hd : Cap x D) (hc : ∀ n, Covered x (W n)) :
    ∃ L, ∀ N, ∃ m, N < common (W m) ∧ Smooth L (common (W m)) ∧
      ∀ b, (tile (W m) b).length / common (W m) ≤ B := by
  obtain ⟨t,ht,hs⟩ := enumerate (P := fun i => Singular (R i))
    (covered_singular x D F.sign hd W R F.step F.nonempty hc F.grow)
  let g := fun i => common (W (t i+1))
  have hg (i) : 0 < g i := Nat.gcd_pos_of_pos_left _ (F.nonempty (t i+1) false)
  have chain (i) : ∃ r, g (i+1) = g i * r ∧ 2 ∣ r ∧
      ∀ e : ℕ, e.Prime → e ∣ r → e ≤ 2*B^2 :=
    consecutive F hd hc _ _ (ht i) (ht (i+1)) (hs i).1 (hs i).2
  refine ⟨g 0 + 2*B^2,?_⟩
  intro N
  refine ⟨t N+1,?_,?_,small_output F _ (ht N)⟩
  · have hdiv := Nat.le_of_dvd (hg N) (power_divides chain N)
    exact lt_of_lt_of_le Nat.lt_two_pow_self ((Nat.le_mul_of_pos_left _ (hg 0)).trans hdiv)
  · intro e he hdv
    rcases prime_support chain N he hdv with h | h
    · exact (Nat.le_of_dvd (hg 0) h).trans (Nat.le_add_right _ _)
    · omega

end Towers.Chain

#print axioms Towers.Chain.count_limit
#print axioms Towers.Chain.action
#print axioms Towers.Chain.regular_segment
#print axioms Towers.Chain.consecutive
#print axioms Towers.Chain.small_output
#print axioms Towers.Chain.enumerate
#print axioms Towers.Chain.prime_chain
