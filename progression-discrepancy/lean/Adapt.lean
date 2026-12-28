import Ledger
open Finset
namespace Adapt

variable {ι κ Ω : Type}

/-- A site may be visited repeatedly. Distinct sites are disjoint at each time. -/
theorem expand_site [DecidableEq κ] (I : Finset ι) (V : Finset κ)
    (s : ι → κ) (d : ι → ℝ) (hs : ∀ i ∈ I, s i ∈ V) :
    (∑ z ∈ V, (∑ i ∈ I with s i = z, d i)^2) = Visits.collision I d s := by
  unfold Visits.collision
  rw [← sum_fiberwise_of_maps_to hs (fun i => ∑ j ∈ I, if s i = s j then d i*d j else 0)]
  apply sum_congr rfl
  intro z _
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2,mul_sum,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  exact if_congr eq_comm rfl rfl

/-- Far pairs have zero mean and near pairs have bounded second moment. -/
theorem budget [DecidableEq κ] (O : Finset Ω) (I : Finset ℕ)
    (s : Ω → ℕ → κ) (d : Ω → ℕ → ℝ) (p : Ω → ℝ)
    (near : ℕ → Finset ℕ) {B : ℕ} (hb : ∀ i ∈ I, (near i).card ≤ B)
    (h : ∀ i ∈ I, ∀ j ∈ I,
        (∑ a ∈ O, p a * (if s a i = s a j then d a i * d a j else 0))
        ≤ if j ∈ near i then 1 else 0) :
    (∑ a ∈ O, p a * Visits.collision I (d a) (s a)) ≤ (I.card:ℝ) * B := by
  simp only [Visits.collision,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  apply (sum_le_sum (s:=I) (h i hi)).trans
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (show I.filter (fun j => j ∈ near i) ⊆ near i from
    fun j hj => (mem_filter.mp hj).2)).trans (hb i hi)

theorem retain {u v k : ℤ} (h : u ≤ v) (hk : 0 ≤ k) :
    (v+k)-(u-k) = v-u+2*k ∧ v-u ≤ (v+k)-(u-k) ∧ u-k ≤ v := by omega

theorem signs (x y : ℤ) (h : x = 1 ∨ x = -1) : x*(x*y) = y := by
  rcases h with rfl|rfl <;> ring

/-- With a fixed agreement list, all outside words can be chosen together. -/
theorem prescribe (b left right : ℤ → ℤ)
    (hb : ∀ i, b i = 1 ∨ b i = -1) :
    ∃ x : ℤ → ℤ, (∀ i < 0, x i = left i) ∧ (∀ i ≥ 0, b i*x i = right i) := by
  refine ⟨fun i => if i < 0 then left i else b i * right i, ?_, ?_⟩
  · intro i hi
    exact if_pos hi
  · intro i hi
    simp only [if_neg (not_lt.mpr hi)]
    exact signs _ _ (hb i)

end Adapt
