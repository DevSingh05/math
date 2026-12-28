import FarTree
import Mathlib.Data.Fin.Tuple.Sort
namespace Tetra.Far
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000

def root (p : K → K) (t : K) : Cell :=
  fun j k => if j.val ≤ t.val then
    (if (p k).val ≤ j.val then P else 0)
    else (if (p k).val < j.val then D else 0)

def orders : List (K → K) := [
  ![0,1,2,3,4],
  ![0,1,2,4,3],
  ![0,1,3,2,4],
  ![0,1,4,2,3],
  ![0,1,3,4,2],
  ![0,1,4,3,2],
  ![0,2,1,3,4],
  ![0,2,1,4,3],
  ![0,3,1,2,4],
  ![0,4,1,2,3],
  ![0,3,1,4,2],
  ![0,4,1,3,2],
  ![0,2,3,1,4],
  ![0,2,4,1,3],
  ![0,3,2,1,4],
  ![0,4,2,1,3],
  ![0,3,4,1,2],
  ![0,4,3,1,2],
  ![0,2,3,4,1],
  ![0,2,4,3,1],
  ![0,3,2,4,1],
  ![0,4,2,3,1],
  ![0,3,4,2,1],
  ![0,4,3,2,1],
  ![1,2,3,4,0],
  ![1,2,4,3,0],
  ![1,3,2,4,0],
  ![1,4,2,3,0],
  ![1,3,4,2,0],
  ![1,4,3,2,0]]

def roots := orders.flatMap fun p => ([0,1,2,3,4] : List K).map (root p)

theorem simplex (y : Gap)
    (h0 : y 0 ≤ 1) (hr : 99/2500 ≤ y 0)
    (h1 : y 1 ≤ y 0) (h2 : y 2 ≤ y 1) (h3 : y 3 ≤ y 2)
    (h4 : y 4 ≤ y 3) (h5 : 0 ≤ y 4) : ∃ t, InCell (root id t) y := by
  let z := y 0 - (1-y 0)*99/2401
  by_cases h6 : y 1 ≤ z
  · refine ⟨0, ![(y 0-z)*2500/99, z-y 1, y 1-y 2, y 2-y 3, y 3-y 4, y 4-0], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> unfold z at * <;> linarith
    · simp [Fin.sum_univ_six, z]; ring
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_six, root, decode, D, P, z]; ring
  by_cases h7 : y 2 ≤ z
  · refine ⟨1, ![(y 0-y 1)*2500/99, (y 1-z)*2500/99, z-y 2, y 2-y 3, y 3-y 4, y 4-0], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> unfold z at * <;> linarith
    · simp [Fin.sum_univ_six, z]; ring
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_six, root, decode, D, P, z] <;> ring
  by_cases h8 : y 3 ≤ z
  · refine ⟨2, ![(y 0-y 1)*2500/99, (y 1-y 2)*2500/99, (y 2-z)*2500/99, z-y 3, y 3-y 4, y 4-0], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> unfold z at * <;> linarith
    · simp [Fin.sum_univ_six, z]; ring
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_six, root, decode, D, P, z] <;> ring
  by_cases h9 : y 4 ≤ z
  · refine ⟨3, ![(y 0-y 1)*2500/99, (y 1-y 2)*2500/99, (y 2-y 3)*2500/99, (y 3-z)*2500/99, z-y 4, y 4-0], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> unfold z at * <;> linarith
    · simp [Fin.sum_univ_six, z]; ring
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_six, root, decode, D, P, z] <;> ring
  · refine ⟨4, ![(y 0-y 1)*2500/99, (y 1-y 2)*2500/99, (y 2-y 3)*2500/99, (y 3-y 4)*2500/99, (y 4-z)*2500/99, z-0], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> unfold z at * <;> linarith
    · simp [Fin.sum_univ_six, z]; ring
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_six, root, decode, D, P, z] <;> ring

set_option maxHeartbeats 12000000 in
private theorem rankList : ∀ a b c d e : K,
    a ≤ b → a ≤ c → a ≤ d →
    a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    ∃ q ∈ orders, a = q 0 ∧ b = q 1 ∧ c = q 2 ∧ d = q 3 ∧ e = q 4 := by
  decide +kernel

theorem listed : ∀ p : K → K, (∀ i j, p i = p j → i = j) →
    (∀ i, i ≠ 4 → p 0 ≤ p i) → ∃ q ∈ orders, ∀ i, p i = q i := by
  intro p inj first
  have ne (i j : K) (h : i ≠ j) : p i ≠ p j := fun e => h (inj i j e)
  obtain ⟨q,mem,h₀,h₁,h₂,h₃,h₄⟩ := rankList (p 0) (p 1) (p 2) (p 3) (p 4)
    (first 1 (by decide)) (first 2 (by decide)) (first 3 (by decide))
    (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide))
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide))
    (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide))
  exact ⟨q,mem,fun i => by fin_cases i <;> assumption⟩

#print axioms listed
theorem cover (x : Gap) (hb : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hr : 99/2500 ≤ x 0 ∨ 99/2500 ≤ x 4) (ho : ∀ i, i ≠ 4 → x i ≤ x 0) :
    ∃ s ∈ roots, InCell s x := by
  let f (i : K) := toLex (-x i, i)
  let σ := Tuple.sort f
  let p : K → K := σ.symm
  let y : Gap := x ∘ σ
  have sorted : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have inject : Function.Injective f := by
    intro i j he
    exact congrArg (fun a => (ofLex a).2) he
  have strict := sorted.strictMono_of_injective (inject.comp σ.injective)
  have first : ∀ i, i ≠ 4 → p 0 ≤ p i := by
    intro i hi
    by_contra! ht
    have bad := strict ht
    simp only [p, Function.comp_apply, Equiv.apply_symm_apply] at bad
    have ok : f 0 ≤ f i := by
      unfold f
      apply Prod.Lex.toLex_le_toLex.mpr
      change -x 0 < -x i ∨ -x 0 = -x i ∧ (0:K) ≤ i
      exact (neg_le_neg (ho i hi)).lt_or_eq.imp_right fun h => ⟨h, Fin.zero_le _⟩
    exact (not_lt_of_ge ok) bad
  have ord : p ∈ orders := by
    obtain ⟨q,hq,e⟩ := listed p (fun _ _ h => σ.symm.injective h) first
    rw [funext e]; exact hq
  have mono : Antitone y := by
    intro i j le
    have m : -x (σ i) ≤ -x (σ j) := Prod.Lex.monotone_fst _ _ (sorted le)
    exact neg_le_neg_iff.mp m
  have mx (k : K) : x k ≤ y 0 := by
    simpa [y] using mono (Fin.zero_le (σ.symm k))
  have low : 99/2500 ≤ y 0 := hr.elim (fun h => h.trans (mx 0)) (fun h => h.trans (mx 4))
  obtain ⟨t,w,hw,sw,rep⟩ := simplex y (hb _).2 low
    (mono (by decide)) (mono (by decide)) (mono (by decide)) (mono (by decide)) (hb _).1
  refine ⟨root p t, List.mem_flatMap.mpr ⟨p,ord,List.mem_map.mpr ⟨t,?_,rfl⟩⟩, w, hw, sw, ?_⟩
  · fin_cases t <;> decide
  · intro k; simpa only [y, Function.comp_apply, p, Equiv.apply_symm_apply, decode, root, id_eq] using rep (p k)

end Tetra.Far
