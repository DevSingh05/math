import Cancellation
import SingularGap

/-! # Singular levels of a two-word hierarchy
The theorem `infinitely_singular` starts from actual nonsampled words occurring
in the signing, a specified sequence of substitutions, and growth along a
subsequence. It uses no upper bound on the number of pieces in a substitution.
-/

namespace Towers.Tiling
open Width Gap

def tile (W : Words) : Bool → Word
  | false => W.1
  | true => W.2

def Placed (x : ℕ → ℤ) (w : Word) : Prop :=
  ∃ a, ∀ i, i < w.length → w[i]?.getD 0 = x (a+i)

theorem read_length (x : ℕ → ℤ) (q a n : ℕ) : (readAP x q a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [readAP,List.length_cons,ih]

theorem read_value (x : ℕ → ℤ) (q a n i : ℕ) (hi : i < n) :
    (readAP x q a n)[i]?.getD 0 = x (a+i*q) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readAP]
    | succ i =>
      rw [readAP, List.getElem?_cons_succ, ih _ i (by omega), Nat.succ_mul,
        show a + q + i*q = a + (i*q + q) by omega]

theorem placement {x : ℕ → ℤ} {w : Word} {q : ℕ} (hw : Placed x w)
    (hq : 0 < q) (hd : q ∣ w.length) : Occurs x q (sample q w) := by
  obtain ⟨a,ha⟩ := hw
  refine ⟨a,List.ext_getElem (read_length _ _ _ _).symm ?_⟩
  intro i hi hj
  have he := read_value x q a (sample q w).length i hi
  rw [List.getElem?_eq_getElem hj, Option.getD_some] at he
  have hl := Nat.mul_lt_mul_of_pos_right hi hq
  rw [sample_length,Nat.div_mul_cancel hd] at hl
  rw [he]
  simp only [sample, List.getElem_map, List.getElem_range, ha _ hl]

theorem signs {x : ℕ → ℤ} {w : Word} (hw : Placed x w) (hs : ∀ i, (x i).natAbs = 1) :
    ∀ z ∈ w, z = 1 ∨ z = -1 := by
  obtain ⟨a,ha⟩ := hw
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  have he := ha i hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [he]
  have h := hs (a+i)
  omega

theorem block_map (W : Words) (p : List Bool) :
    readTiles W p = p.flatMap (tile W) := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> rw [readTiles,ih] <;> rfl

theorem compose {U V : Words} (hu : ∀ i, ∃ p : List Bool, tile U i = p.flatMap (tile V))
    (p : List Bool) : ∃ t : List Bool, readTiles U p = t.flatMap (tile V) := by
  rw [block_map]
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons i p ih =>
    obtain ⟨l,hl⟩ := hu i
    obtain ⟨t,ht⟩ := ih
    exact ⟨l ++ t,by rw [List.flatMap_cons,hl,ht,List.flatMap_append]⟩

theorem sample_tile (q : ℕ) (W : Words) (i : Bool) :
    tile (sampled q W) i = sample q (tile W i) := by cases i <;> rfl

theorem builds (U : ℕ → Words) (R : ℕ → Rule)
    (hstep : ∀ n, U (n+1) = substitute (R n) (U n)) (n m : ℕ) (h : n ≤ m) :
    ∀ i, ∃ p : List Bool, tile (U m) i = p.flatMap (tile (U n)) := by
  induction m, h using Nat.le_induction with
  | base => exact fun i => ⟨[i],by simp⟩
  | succ m _ ih =>
    rw [hstep]
    rintro (_|_)
    · exact compose ih (R m).1
    · exact compose ih (R m).2

theorem rule_segment (U : ℕ → Words) (R : ℕ → Rule)
    (hstep : ∀ n, U (n+1) = substitute (R n) (U n)) (n m : ℕ) (h : n ≤ m) :
    ∃ rs, U m = iterateRules rs (U n) ∧ ∀ r ∈ rs, ∃ j, n ≤ j ∧ R j = r := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[],rfl,by simp⟩
  | succ m hm ih =>
    obtain ⟨rs,he,hr⟩ := ih
    have app (l : List Rule) (W : Words) :
        iterateRules (l ++ [R m]) W = substitute (R m) (iterateRules l W) := by
      induction l generalizing W with
      | nil => rfl
      | cons r l ih => rw [List.cons_append,iterateRules,ih,iterateRules]
    refine ⟨rs ++ [R m],by rw [app,← he,hstep],?_⟩
    intro r h
    rcases List.mem_append.mp h with h' | h'
    · exact hr _ h'
    · exact ⟨m,hm,(List.mem_singleton.mp h').symm⟩

theorem infinitely_singular (x : ℕ → ℤ) (D : ℕ → ℕ)
    (hs : ∀ i, (x i).natAbs = 1) (hd : Cap x D)
    (W : ℕ → Words) (R : ℕ → Rule)
    (hstep : ∀ n, W (n+1) = substitute (R n) (W n))
    (hw : ∀ n i, 0 < (tile (W n) i).length)
    (ho : ∀ n i, Placed x (tile (W n) i))
    (hgrow : ∀ n L, ∃ m, n < m ∧ ∀ i, L < (tile (W m) i).length)
    (n : ℕ) : ∃ j, n ≤ j ∧ det (matrix (R j)).1 (matrix (R j)).2 = 0 := by
  let q := common (W n)
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (hw n false)
  let U := fun m => sampled q (W (n+m))
  have ha (m : ℕ) : aligned q (W (n+m)) := by
    induction m with
    | zero => exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
    | succ m ih =>
      rw [← Nat.add_assoc,hstep]
      exact (sample_rule hq ih _).1
  have had (m i) : q ∣ (tile (W (n+m)) i).length := by
    cases i
    · exact (ha m).1
    · exact (ha m).2
  have hlen (m i) : (tile (U m) i).length * q = (tile (W (n+m)) i).length := by
    unfold U
    rw [sample_tile,sample_length,Nat.div_mul_cancel (had m i)]
  have hp (m i) : tile (U m) i ≠ [] := by
    intro h
    have z := hlen m i
    rw [h,List.length_nil,Nat.zero_mul] at z
    exact (Nat.ne_of_lt (hw (n+m) i)) z
  have hv (m i) : Occurs x q (tile (U m) i) := by
    unfold U
    rw [sample_tile]
    exact placement (ho _ _) hq (had m i)
  have hg (m L : ℕ) : ∃ k, m < k ∧ ∀ i, L < (tile (U k) i).length := by
    obtain ⟨k,hk,h⟩ := hgrow (n+m) (L*q)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
    refine ⟨t,by omega,?_⟩
    intro i
    have he := h i
    rw [← hlen] at he
    exact Nat.lt_of_mul_lt_mul_right he
  have hu (m : ℕ) : U (m+1) = substitute (R (n+m)) (U m) := by
    unfold U
    rw [← Nat.add_assoc,hstep]
    exact (sample_rule hq (ha m) _).2
  obtain ⟨m,hm⟩ := Width.cancellation x D q hq hs hd (fun k => tile (U k))
    hp hv hg (builds U (fun k => R (n+k)) hu)
  obtain ⟨rs,he,hr⟩ := rule_segment W R hstep n (n+m) (by omega)
  have hz : column total (sampled q (iterateRules rs (W n))) = (0,0) := by
    rw [← he]
    exact Prod.ext (hm m le_rfl false) (hm m le_rfl true)
  obtain ⟨r,hr',hd'⟩ := word_singular rs (W:=W n) (hw n false)
    (signs (ho n false) hs) (signs (ho n true) hs) hz
  obtain ⟨j,hj,rfl⟩ := hr r hr'
  exact ⟨j,hj,hd'⟩


/-- At each threshold, some contiguous factor consists of at least that
many tiles. No relation is imposed between the origins of these factors. -/
def Covered (x : ℕ → ℤ) (W : Words) : Prop :=
  ∀ N : ℕ, ∃ p : List Bool, N ≤ p.length ∧ Occurs x 1 (readTiles W p)

theorem placed_of_one {x : ℕ → ℤ} {w : Word} (h : Occurs x 1 w) : Placed x w := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro i hi
  have h' := read_value x 1 a w.length i hi
  rw [← ha,Nat.mul_one] at h'
  exact h'

theorem both_occur {x : ℕ → ℤ} {D : ℕ → ℕ} {W : Words}
    (hs : ∀ i, (x i).natAbs = 1) (hd : Cap x D)
    (hw : ∀ i, 0 < (tile W i).length)
    (hc : Covered x W) (i : Bool) : Placed x (tile W i) := by
  let bound := fun a b => D ((tile W a ++ tile W b).length*1)
  let k := bound false false + bound false true + bound true false + bound true true + 1
  obtain ⟨p,hp,h⟩ := hc (2*k + 4)
  rw [block_map] at h
  apply placed_of_one
  refine subword h (bend_both (long_bend (tile W) k p hp ?_) i)
  intro a b hl
  have hn : tile W a ++ tile W b ≠ [] := by
    intro he
    have hh := congrArg List.length he
    rw [List.length_append,List.length_nil] at hh
    have := hw a
    omega
  have hh : k ≤ bound a b := power_bound hs hd (by decide : 0 < 1) hn (subword h hl)
  unfold k at hh
  cases a <;> cases b <;> omega

theorem covered_singular (x : ℕ → ℤ) (D : ℕ → ℕ)
    (hs : ∀ i, (x i).natAbs = 1) (hd : Cap x D)
    (W : ℕ → Words) (R : ℕ → Rule)
    (hstep : ∀ n, W (n+1) = substitute (R n) (W n))
    (hw : ∀ n i, 0 < (tile (W n) i).length)
    (hc : ∀ n, Covered x (W n))
    (hgrow : ∀ n L, ∃ m, n < m ∧ ∀ i, L < (tile (W m) i).length)
    (n : ℕ) : ∃ j, n ≤ j ∧ det (matrix (R j)).1 (matrix (R j)).2 = 0 :=
  infinitely_singular x D hs hd W R hstep hw (fun m => both_occur hs hd (hw m) (hc m)) hgrow n

/-- Directly supplies the progression test in `Towers.Gap.word_gap`. -/
theorem covered_test {x : ℕ → ℤ} {D : ℕ → ℕ} {W : Words} {q : ℕ}
    (hd : Cap x D) (hq : 0 < q) (ha : aligned q W)
    (hw : ∀ i, 0 < (tile W i).length) (hc : Covered x W) :
    ∃ d : ℕ, ∀ N : ℕ, ∃ p : List Bool,
      let w := readTiles W p
      (sample q w).sum.natAbs ≤ d ∧ N ≤ w.length / q := by
  have hl (p : List Bool) : p.length ≤ (readTiles W p).length := by
    rw [block_map]
    induction p with
    | nil => simp
    | cons i p ih =>
      have := hw i
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  refine ⟨D q,?_⟩
  intro N
  obtain ⟨p,hp,h⟩ := hc (N*q)
  obtain ⟨a,he⟩ := placement (placed_of_one h) hq (sample_tiles hq ha p).1
  refine ⟨p,?_⟩
  dsimp only
  constructor
  · rw [he]
    exact hd q hq _ _
  · exact (Nat.le_div_iff_mul_le hq).mpr (hp.trans (hl p))
end Towers.Tiling

#print axioms Towers.Tiling.read_length
#print axioms Towers.Tiling.read_value
#print axioms Towers.Tiling.placement
#print axioms Towers.Tiling.signs
#print axioms Towers.Tiling.block_map
#print axioms Towers.Tiling.compose
#print axioms Towers.Tiling.sample_tile
#print axioms Towers.Tiling.builds
#print axioms Towers.Tiling.rule_segment
#print axioms Towers.Tiling.infinitely_singular
#print axioms Towers.Tiling.placed_of_one
#print axioms Towers.Tiling.both_occur
#print axioms Towers.Tiling.covered_singular
#print axioms Towers.Tiling.covered_test
