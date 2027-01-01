import Category
import Grid
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp

section InstallPart

/-! From the finite beam and net estimates to a uniform, strict lower bound. -/
noncomputable section
open Filter Topology Set
namespace VacuumRate

def digits (k H : ℕ) : ℕ := 2 ^ (k*H)
abbrev Controls (J k H : ℕ) := Fin 64 → Fin J → Fin (digits k H)
theorem digits_pos (k H : ℕ) : 0 < (digits k H : ℝ) := by unfold digits; positivity

theorem entropy {k H T : ℕ} (hk : 0 < k) (hH : 4 ≤ H)
    (hT : T ≤ 2^(k*(16*(2*H+H+1)+1))) : T < digits k H ^ 64 := by
  unfold digits
  rw [← pow_mul, mul_assoc]
  exact hT.trans_lt (pow_lt_pow_right₀ (by decide)
    (Nat.mul_lt_mul_of_pos_left (by omega) hk))

theorem slack (N : ℕ) : N < 8*(N+1) ∧ 4*(N+1)+1 ≤ 8*(N+1)-2*N := by omega

theorem digit_scale (k H : ℕ) : time k ^ H = (digits k H : ℝ)⁻¹ := by
  simp [time,digits,one_div,pow_mul]

theorem transfer {k H : ℕ} {s c z w : ℝ} (hs : 0 < s)
    (ht : time k < s * c / 4)
    (hz : c / (digits k H : ℝ) / 2 < |z|)
    (he : |w - time k ^ (2*H) * s * z| ≤
      time k ^ (2*H) * s * (c / (digits k H : ℝ) / 4)) :
    time k ^ (2*H+H+1) < |w| := by
  have hm := digits_pos k H
  have ht' := time_pos k
  have hq := mul_lt_mul_of_pos_left hz (show 0 < time k ^ (2*H) * s by positivity)
  have tri := abs_sub w (w - time k ^ (2*H) * s * z)
  rw [sub_sub_cancel,abs_mul,abs_of_pos (show 0 < time k ^ (2*H) * s by positivity)] at tri
  have ha := mul_lt_mul_of_pos_left ht
    (show 0 < time k ^ (2*H) * (digits k H : ℝ)⁻¹ by positivity)
  rw [pow_succ,pow_add,digit_scale k H]
  simp only [div_eq_mul_inv] at *
  linarith

variable {Y X : Type*}

/-- The center of a comparison is a net test on launch and the normalized
ten-dimensional contrast. The estimate is uniform over the entire grid. -/
structure Design (f : Y → ℕ → X → Fin 64 → ℝ) (U : Set Y) (k H : ℕ) where
  T : ℕ
  J : ℕ
  net : T ≤ 2^(k*(16*(2*H+H+1)+1))
  family : Controls J k H → Y
  inside : ∀ u, family u ∈ U
  center : X → Fin T
  pivot : Fin T → Fin 64 → Fin J
  a : Fin T → Fin 64 → ℝ
  b : Fin T → Controls J k H → Fin 64 → ℝ
  c : ℝ
  pos : 0 < c
  slope : ∀ t i, c ≤ |a t i|
  tri : ∀ t u v, (∀ i j, j ≠ pivot t i → u i j = v i j) →
    ∀ i, (∀ l, i < l → u l (pivot t l) = v l (pivot t l)) → b t u i = b t v i
  s : X → ℝ
  size : ∀ x, 0 < s x
  room : ∀ x, time k < s x * c / 4
  approx : ∀ u x i, let t := center x
    |f (family u) k x i - time k ^ (2*H) * s x *
      (b t u i + a t i * (2 / (digits k H : ℝ)) * (u i (pivot t i)).val)| ≤
        time k ^ (2*H) * s x * (c / (digits k H : ℝ) / 4)

theorem finite_block {f : Y → ℕ → X → Fin 64 → ℝ} {U : Set Y} {k H : ℕ}
    (hk : 0 < k) (hH : 4 ≤ H) (D : Design f U k H) :
    (U ∩ Loud f k (time k ^ (2*H+H+1))).Nonempty := by
  have hdiv := div_pos D.pos (digits_pos k H)
  have hc : Fintype.card (Fin D.T) < digits k H ^ 64 := by
    simpa using entropy hk hH D.net
  obtain ⟨u,hu⟩ := Grid.avoid_affine D.pivot D.a D.b (fun _ _ _ => 0)
    D.c 0 (D.c / (digits k H : ℝ) / 2) D.tri D.slope (by simp) (by linarith) hc
  refine ⟨D.family u,D.inside u,?_⟩
  intro x
  obtain ⟨i,hi⟩ := hu (D.center x)
  rw [add_zero] at hi
  exact ⟨i,transfer (D.size x) (D.room x) hi (D.approx u x i)⟩

variable [TopologicalSpace Y]

def Supply (f : Y → ℕ → X → Fin 64 → ℝ) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ H ≥ 4, ∀ᶠ k in atTop, Nonempty (Design f U k H)

theorem supply_power {f : Y → ℕ → X → Fin 64 → ℝ} (h : Supply f) : LocalPower f := by
  intro U hU hu
  obtain ⟨H,hH,hD⟩ := h U hU hu
  refine ⟨2*H+H+1,?_⟩
  filter_upwards [eventually_gt_atTop 0,hD] with k hk hD'
  exact finite_block hk hH hD'.some

theorem generic_iff [TopologicalSpace X] [CompactSpace X] [BaireSpace Y] [Nonempty Y]
    {f : Y → ℕ → X → Fin 64 → ℝ} (g : ℕ → ℝ)
    (hf : ∀ k i, Continuous (fun z : Y × X => f z.1 k z.2 i))
    (supply : Supply f) (pair : ∀ y, ∃ x, ∀ i, Flat (fun k => f y k x i)) :
    (∀ᶠ y in residual Y, Bursts f g y) ↔ Beats g := by
  constructor
  · intro h
    obtain ⟨S,hsub,_,hd⟩ := mem_residual.mp h
    obtain ⟨y,hy⟩ := hd.nonempty
    obtain ⟨x,hx⟩ := pair y
    exact of_not_not fun hg => no_bursts hg hx (hsub hy)
  · intro hg
    exact generic_bursts hg (fun k b => loud_open k b (hf k)) (supply_power supply)

#print axioms digits_pos
#print axioms entropy
#print axioms slack
#print axioms digit_scale
#print axioms transfer
#print axioms finite_block
#print axioms supply_power
#print axioms generic_iff
end VacuumRate

end
end InstallPart

section BlocksPart

/-! A finite list at each scale can encode all well-spaced tuples.
A compact product of these lists allows one invocation of the grid argument.
Every exceptional count below is per comparison. -/
noncomputable section
open Filter Topology
namespace VacuumRate.Blocks

def Spaced (s : ℕ) (p : Fin 64 → ℕ) : Prop := ∀ i j, i < j → p i + s ≤ p j

/-- Increasing lists of integers cannot contract gaps in the ranks. -/
theorem rank_gap {n : ℕ} (e : Fin n ↪o ℕ) (i j : Fin n) (h : i ≤ j) :
    e i + (j.val - i.val) ≤ e j := by
  have aux (m : ℕ) (hm : i.val ≤ m) :
      ∀ hmn : m < n, e i + (m - i.val) ≤ e ⟨m,hmn⟩ := by
    induction m,hm using Nat.le_induction with
    | base => intro hmn; simp
    | succ m _ ih =>
      intro hmn
      have hm' : m < n := by omega
      have hb : e ⟨m,hm'⟩ < e ⟨m+1,hmn⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have ha := ih hm'
      omega
  exact aux j.val h j.isLt

/-- Take sorted ranks 0,s,...,63s. -/
theorem extract {S : Finset ℕ} {s : ℕ} (h : 63*s < S.card) :
    ∃ p : Fin 64 → ℕ, Spaced s p ∧ ∀ i, p i ∈ S := by
  let idx (i : Fin 64) : Fin S.card :=
    ⟨i.val*s,(Nat.mul_le_mul_right s (show i.val ≤ 63 by omega)).trans_lt h⟩
  let e := S.orderEmbOfFin rfl
  refine ⟨fun i => e (idx i),?_,fun i => S.orderEmbOfFin_mem rfl _⟩
  intro i j hij
  have hi : (idx i).val + s ≤ (idx j).val := by
    have := Nat.mul_le_mul_right s (show i.val + 1 ≤ j.val from hij)
    simpa [idx, Nat.add_mul] using this
  have hle : idx i ≤ idx j := Fin.mk_le_mk.mpr (by change (idx i).val ≤ (idx j).val; omega)
  have hgap := rank_gap e (idx i) (idx j) hle
  change e (idx i) + s ≤ e (idx j)
  omega

/-- When the positions already index a strided list, apply this with s=1. -/
theorem few {S : Finset ℕ} {s : ℕ} {F : ℕ → ℝ} {b : ℝ}
    (h : ∀ p, Spaced s p → (∀ i, p i ∈ S) → ∃ i, b < |F (p i)|) :
    (S.filter (fun j => |F j| ≤ b)).card ≤ 63*s := by
  by_contra! hbad
  obtain ⟨p,hp,hmem⟩ := extract hbad
  obtain ⟨i,hi⟩ := h p hp (fun j => (Finset.mem_filter.mp (hmem j)).1)
  exact hi.not_ge (Finset.mem_filter.mp (hmem i)).2

variable {X Y : Type*} {L : ℕ → ℕ}

abbrev Choices (L : ℕ → ℕ) := ∀ k : ℕ, Fin (L k + 1)
abbrev ListAt (L : ℕ → ℕ) := ∀ k : ℕ, Fin (L k + 1) → Fin 64 → ℕ

/-- The finite list at scale k is read from the k-th coordinate only. -/
def reads (J : ListAt L) (f : Y → ℕ → ℕ → X → ℝ)
    (y : Y) (k : ℕ) (w : X × Choices L) (i : Fin 64) :=
  f y k (J k (w.2 k) i) w.1

def Covers (J : ListAt L) (S : ℕ → Finset ℕ) (s : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ p, Spaced s p → (∀ i, p i ∈ S k) → ∃ l, J k l = p

theorem reads_continuous [TopologicalSpace X] [TopologicalSpace Y]
    (J : ListAt L) {f : Y → ℕ → ℕ → X → ℝ}
    (hf : ∀ k j, Continuous (fun z : Y × X => f z.1 k j z.2)) (k : ℕ) (i : Fin 64) :
    Continuous (fun z : Y × (X × Choices L) => reads J f z.1 k z.2 i) := by
  have hc : Continuous (fun z : Fin (L k + 1) × (Y × X) => f z.2.1 k (J k z.1 i) z.2.2) :=
    continuous_prod_of_discrete_left.mpr (fun l => hf k (J k l i))
  have h : Continuous (fun z : Y × (X × Choices L) => (z.2.2 k, z.1, z.2.1)) :=
    ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact hc.comp h

variable {J : ListAt L} {S : ℕ → Finset ℕ} {s : ℕ} {g : ℕ → ℝ}
    {f : Y → ℕ → ℕ → X → ℝ}

def OftenFew (S : ℕ → Finset ℕ) (s : ℕ) (f : Y → ℕ → ℕ → X → ℝ) (g : ℕ → ℝ) (y : Y) :=
  ∀ n N : ℕ, ∃ k ≥ N, ∀ x,
    ((S k).filter (fun j => |f y k j x| ≤ ((n : ℝ)+1)*g k)).card ≤ 63*s

theorem few_of_bursts (hj : Covers J S s) {y : Y} (hb : Bursts (reads J f) g y) :
    OftenFew S s f g y := by
  intro n N
  obtain ⟨K,hK⟩ := eventually_atTop.mp hj
  obtain ⟨k,hk,h⟩ := hb n (max N K)
  refine ⟨k,le_of_max_le_left hk,fun x => ?_⟩
  apply few (F := fun j => f y k j x)
  intro p hp hm
  obtain ⟨l,hl⟩ := hK k (le_of_max_le_right hk) p hp hm
  let z : Choices L := fun _ => 0
  simpa [reads,hl] using h (x,Function.update z k l)

theorem generic_few [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (hj : Covers J S s) (hf : ∀ k j, Continuous (fun z : Y × X => f z.1 k j z.2))
    (hs : Supply (reads J f)) (hg : Beats g) :
    ∀ᶠ y in residual Y, OftenFew S s f g y := by
  apply (generic_bursts hg _ (supply_power hs)).mono (fun _ => few_of_bursts hj)
  exact fun k b => loud_open k b (reads_continuous J hf k)

#print axioms Spaced
#print axioms rank_gap
#print axioms extract
#print axioms few
#print axioms Choices
#print axioms ListAt
#print axioms reads
#print axioms Covers
#print axioms reads_continuous
#print axioms OftenFew
#print axioms few_of_bursts
#print axioms generic_few

end VacuumRate.Blocks

namespace VacuumRate.Blocks
open Filter

/-- Each sufficiently long finite set has a list of at most |S|^64 entries.
Every entry has the required spacing, and every spaced tuple occurs. -/
theorem finite_list {s : ℕ} {S : Finset ℕ} (h : 63*s < S.card) :
    ∃ l : ℕ, l+1 ≤ S.card^64 ∧ ∃ J : Fin (l+1) → Fin 64 → ℕ,
       (∀ m, Spaced s (J m) ∧ ∀ i, J m i ∈ S) ∧
       ∀ p, Spaced s p → (∀ i, p i ∈ S) → ∃ m, J m = p := by
  classical
  let T := {q : Fin 64 → S // Spaced s (fun i => (q i).val)}
  obtain ⟨p,hp,hm⟩ := extract h
  have hpos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨⟨fun i => ⟨p i,hm i⟩,hp⟩⟩
  let l := Fintype.card T - 1
  have he : Fintype.card T = l + 1 := by unfold l; omega
  have hsize : Fintype.card T ≤ S.card^64 := by
    have hin : Function.Injective (fun x : T => x.val) := Subtype.val_injective
    simpa using Fintype.card_le_of_injective _ hin
  let e : Fin (l+1) ≃ T := (Fintype.equivFinOfCardEq he).symm
  refine ⟨l,he ▸ hsize,fun m i => ((e m).val i).val,
    fun m => ⟨(e m).property,fun i => ((e m).val i).property⟩,?_⟩
  intro q hq hmem
  let u : T := ⟨fun i => ⟨q i,hmem i⟩,hq⟩
  refine ⟨e.symm u,?_⟩
  simp only [Equiv.apply_symm_apply]
  rfl

/-- For the finitely many scales without enough indices, the entries are unused. -/
theorem covered_list {s : ℕ} {S : ℕ → Finset ℕ}
    (h : ∀ᶠ k in atTop, 63*s < (S k).card) :
    ∃ (L : ℕ → ℕ) (J : ListAt L), Covers J S s ∧
      ∀ᶠ k in atTop, L k + 1 ≤ (S k).card^64 ∧
        ∀ m, Spaced s (J k m) ∧ ∀ i, J k m i ∈ S k := by
  have hi (k : ℕ) : ∃ (l : ℕ) (j : Fin (l+1) → Fin 64 → ℕ), 63*s < (S k).card →
      (l+1 ≤ (S k).card^64 ∧ ∀ m, Spaced s (j m) ∧ ∀ i, j m i ∈ S k) ∧
      ∀ p, Spaced s p → (∀ i, p i ∈ S k) → ∃ m, j m = p := by
    by_cases hk : 63*s < (S k).card
    · obtain ⟨l,hl,j,hj,hp⟩ := finite_list hk
      exact ⟨l,j,fun _ => ⟨⟨hl,hj⟩,hp⟩⟩
    · exact ⟨0,fun _ _ => 0,fun he => (hk he).elim⟩
  choose L J hJ using hi
  exact ⟨L,J,h.mono (fun k hk => (hJ k hk).2),h.mono (fun k hk => (hJ k hk).1)⟩

theorem sixty_three {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {L : ℕ → ℕ} {J : ListAt L} {S : ℕ → Finset ℕ}
    {g : ℕ → ℝ} {f : Y → ℕ → ℕ → X → ℝ}
    (hj : Covers J S 1) (hf : ∀ k j, Continuous (fun z : Y × X => f z.1 k j z.2))
    (hs : Supply (reads J f)) (hg : Beats g) :
    ∀ᶠ y in residual Y, ∀ n N : ℕ, ∃ k ≥ N, ∀ x,
      ((S k).filter (fun j => |f y k j x| ≤ ((n:ℝ)+1)*g k)).card ≤ 63 := by
  simpa [OftenFew] using generic_few hj hf hs hg

#print axioms finite_list
#print axioms covered_list
#print axioms sixty_three
end VacuumRate.Blocks

end
end BlocksPart
