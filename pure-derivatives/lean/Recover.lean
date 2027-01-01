import WordBound
import Functional

/-!
# A positive certificate for each bit of a path through bounded lists

The lists may be given only by an enumeration. At each named length a
certificate uses d observed entries, with no negative membership tests.
The last check only needs finitely many bits of the comparison tape.
-/
open Filter Set PiNat TableForecast
noncomputable section
namespace Recover

def cert (R : ℕ → Finset Word) (d t : ℕ) (w : Word) (m : ℕ) (bit : Bool) : Prop :=
  ∃ S : Finset ℕ, ∃ L : ℕ → Finset Word,
    (∀ n ∈ S, t ≤ n ∧ (L n).card = d ∧ L n ⊆ R n) ∧
    ∀ y : Tape, stem y w.length = w → (∀ n ∈ S, stem y n ∈ L n) → y m = bit

def decodes (R : ℕ → Finset Word) (x : Tape) : Prop :=
  ∃ d t w, ∀ m bit, cert R d t w m bit ↔ x m = bit

def pad {n : ℕ} (z : Fin n → Bool) : Tape :=
  fun i => if h : i < n then z ⟨i,h⟩ else false

theorem finite_check (S : Finset ℕ) (L : ℕ → Finset Word) (w : Word) (m : ℕ)
    (bit : Bool) (N : ℕ) (hw : w.length ≤ N) (hm : m < N) (hS : ∀ n ∈ S, n ≤ N) :
    (∀ y : Tape, stem y w.length = w → (∀ n ∈ S, stem y n ∈ L n) → y m = bit) ↔
    (∀ z : Fin N → Bool, stem (pad z) w.length = w →
      (∀ n ∈ S, stem (pad z) n ∈ L n) → pad z m = bit) := by
  refine ⟨fun h z => h (pad z), ?_⟩
  intro h y hy hy'
  let z : Fin N → Bool := fun i => y i
  have ha (i : ℕ) (hi : i < N) : pad z i = y i := by simp [pad, z, hi]
  have he (n : ℕ) (hn : n ≤ N) : stem (pad z) n = stem y n :=
    congrArg List.ofFn (funext fun i : Fin n => ha i (lt_of_lt_of_le i.isLt hn))
  rw [← ha m hm]
  refine h z ((he w.length hw).trans hy) ?_
  intro n hn
  rw [he n (hS n hn)]
  exact hy' n hn

theorem bounded {R : ℕ → Finset Word} {x : Tape} {k : ℕ}
    (hw : ∀ᶠ n in atTop, (R n).card ≤ k)
    (hx : ∀ᶠ n in atTop, stem x n ∈ R n) :
    decodes R x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hw.and hx)
  obtain ⟨d,_,t,ht,N,hN,hc⟩ := Narrow.retained_lists (L := R) (E := Ici M)
    (fun m => ⟨max m M, le_max_left _ _, mem_Ici.mpr (le_max_right m M)⟩)
    (fun n hn => (hM n hn).1)
  obtain ⟨l,hl⟩ := Narrow.finite_recovery (N := N) (L := fun i => R (N i))
    hN.tendsto_atTop (fun i => (hc i).2.2.le) x (fun i => (hM _ (hc i).2.1).2)
  have hlen : (stem x l).length = l := List.length_ofFn
  refine ⟨d,max t M,stem x l,?_⟩
  intro m bit
  constructor
  · rintro ⟨S,L,hL,hforce⟩
    apply hforce x (by rw [hlen])
    intro n hn
    obtain ⟨hlo,hcard,hsub⟩ := hL n hn
    obtain ⟨htn,hmn⟩ := max_le_iff.mp hlo
    rw [Narrow.complete_at_size hsub hcard.ge (ht n htn hmn)]
    exact (hM n hmn).2
  · intro hb
    obtain ⟨u,_,hu⟩ := hl (m+1)
    refine ⟨u.image N,R,?_,?_⟩
    · intro n hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨max_le (hc i).1 (hc i).2.1,(hc i).2.2,Finset.Subset.refl _⟩
    · intro y hy h
      rw [hlen] at hy
      exact (hu y (Narrow.same hy) (fun i hi => h _ (Finset.mem_image_of_mem N hi))
        m (Nat.lt_succ_self m)).trans hb

#print axioms finite_check
#print axioms bounded
end Recover
