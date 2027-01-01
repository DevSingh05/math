import Realize
import WordBound

/-!
# Finite certificate search and the sufficient condition

A certificate names finitely many lengths and d distinct words at
each length. The last condition only inspects bits up to the largest
named length, the stem length and the requested bit. The search
assumption concerns all valid tables and any stem. It does not
refer to the target tape.
-/

open MeasureTheory PiNat Set Filter Topology Realization TableForecast TightTables
open scoped ENNReal
noncomputable section
namespace Criterion

def cert (k : Word → ℕ) (K h : ℕ → ℕ) (c e d t : ℕ) (w : Word) (m : ℕ) (bit : Bool) : Prop :=
  ∃ S : Finset ℕ, ∃ L : ℕ → Finset Word,
    (∀ n ∈ S, t ≤ n ∧ K n ≤ h n + c ∧ (L n).card = d ∧
      L n ⊆ Narrow.candidates k h c e n) ∧
    ∀ y : Tape, stem y w.length = w → (∀ n ∈ S, stem y n ∈ L n) → y m = bit

def search (k : Word → ℕ) (K : ℕ → ℕ) (R : ℕ → ℕ → Set Tape) (c e : ℕ)
    (b : Tape) (F : ℕ → Machine) : Prop :=
  ∀ d t w, ∃ i, ∀ y, valid R K y → ∀ m bit,
    cert k K (first R y) c e d t w m bit →
    (¬ cert k K (first R y) c e d t w m (!bit)) →
    ∃ s, (F i).run s m b y = some bit

theorem decode {k : Word → ℕ} {K : ℕ → ℕ} {R : ℕ → ℕ → Set Tape} {c e : ℕ}
    {b x : Tape} {F : ℕ → Machine} {C : ℝ}
    (hcode : ∀ n, (∑ w ∈ Narrow.words n, ((2 : ℝ)^k w)⁻¹) ≤ C * ((2 : ℝ)^K n)⁻¹)
    (htriv : ∀ n, k (stem x n) ≤ K n + e)
    (hs : search k K R c e b F) (y : Tape) (hv : valid R K y)
    (hlo : ∀ n, first R y n ≤ K n) (hacc : ∀ M, ∃ n ≥ M, K n ≤ first R y n + c) :
    ∃ i, y ∈ success (F i) b x := by
  obtain ⟨d,_,t,ht,N,_,hr,l,hl⟩ := Narrow.recovery_of_coding (x := x) hcode hlo hacc htriv
  obtain ⟨i,hi⟩ := hs d t (stem x l)
  have hlen : (stem x l).length = l := List.length_ofFn
  refine ⟨i, ?_⟩
  intro m
  apply hi y hv m (x m)
  · obtain ⟨u,_,hu⟩ := hl (m+1)
    refine ⟨u.image N, Narrow.candidates k (first R y) c e, ?_, ?_⟩
    · intro n hn
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨(hr j).1, (hr j).2.1, (hr j).2.2, Finset.Subset.refl _⟩
    · intro z hz hz'
      have he : stem z l = stem x l := by simpa only [hlen] using hz
      exact hu z (Narrow.same he) (fun j hj => hz' _ (Finset.mem_image_of_mem N hj))
        m (Nat.lt_succ_self m)
  · rintro ⟨S,L,hL,hforce⟩
    have he := hforce x (by rw [hlen]) (by
      intro n hn
      obtain ⟨ha,hb,hc,hd⟩ := hL n hn
      rw [Narrow.complete_at_size hd hc.ge (ht n ha hb)]
      exact Narrow.prefix_candidate (htriv n) hb)
    simp at he

open Realize
variable {μ fairCoin : Measure Tape} [IsProbabilityMeasure μ] [IsProbabilityMeasure fairCoin]

theorem atom_of_trivial (K : ℕ → ℕ) (R : ℕ → ℕ → Set Tape)
    (hm : ∀ n l, MeasurableSet (R n l))
    (hv : ∀ᵐ y ∂μ, valid R K y) (c : ℕ)
    (hmed : ∀ n l, (2 : ℝ≥0∞)⁻¹ < μ (R n l) → K n ≤ l + c)
    (x b : Tape) (F : ℕ → Machine)
    (k : Word → ℕ) (e : ℕ) (C : ℝ)
    (hcode : ∀ n, (∑ w ∈ Narrow.words n, ((2 : ℝ)^k w)⁻¹) ≤ C * ((2 : ℝ)^K n)⁻¹)
    (htriv : ∀ n, k (stem x n) ≤ K n + e)
    (hs : search k K R c e b F)
    (a Y : ℕ → Tape) (ha : Tendsto a atTop (𝓝 b))
    (u v : ℕ → ℕ) (β : ℝ) (hb : β ≤ 1)
    (r : ℕ → ℝ) (h0 : r 0 = 0) (hmon : Monotone r) (hbelow : ∀ n, r n < β)
    (ht : Tendsto r atTop (𝓝 β)) (hlaw : ErrorRatio μ β r Y)
    (hdy : ∀ j, increment r j = (u j : ℝ) * (1/2:ℝ)^(v j))
    (hf : CylinderSplit.Fair fairCoin)
    (hx : ∀ i, x ∉ ⋂ k, test fairCoin (data (F i) a Y u v) k)
    (σ : ℕ → ℕ → Measure Tape) [∀ i k, IsFiniteMeasure (σ i k)] (ρ : Measure Tape)
    (hr : ∀ i k l, Tendsto (ratio fairCoin (data (F i) a Y u v) β k (cylinder x l))
      atTop (𝓝 ((σ i k).real (cylinder x l))))
    (habs : ∀ i k, σ i k ≪ ρ) :
    (∃ i j, 0 < σ i j {x}) ∧ 0 < ρ {x} := by
  exact atom_of_tables K R hm hv c hmed x b F (decode hcode htriv hs)
    a Y ha u v β hb r h0 hmon hbelow ht hlaw hdy hf hx σ ρ hr habs

#print axioms decode
#print axioms atom_of_trivial
end Criterion
