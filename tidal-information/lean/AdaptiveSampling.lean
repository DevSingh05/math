import FiveReadings
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Instances.Real.Lemmas
import Sharpness

section StrategyPart

/-!
# Exact adaptive queries

After each answer the continuation may depend on the answer. Future
queries must be strictly later. This definition asks only for a deterministic decision
tree, without a regularity condition on the rule selecting times.
-/
open Set
namespace Adaptive
variable {ι X : Type*}

def wins (Y : ι → X → ℝ → ℝ) : ℕ → (ι → Set X) → Set ℝ → Prop
  | 0, A, _ => ∀ i j, (A i).Nonempty → (A j).Nonempty → i = j
  | n+1, A, W => ∃ t ∈ W, ∀ b : ℝ, wins Y n (fun i => {x ∈ A i | Y i x t = b}) (W ∩ Ioi t)

theorem transfer {Z : Type*} {Y : ι → X → ℝ → ℝ} {F : ι → Z → ℝ → ℝ}
    {n : ℕ} {A : ι → Set X} {B : ι → Set Z} {W V : Set ℝ} (hsub : V ⊆ W)
    (hs : ∀ i, ∀ x ∈ A i, ∃ y ∈ B i, ∀ t ∈ V, Y i x t = F i y t)
    (hw : wins F n B V) : wins Y n A W := by
  induction n generalizing A B W V with
  | zero =>
    intro i j hi hj
    obtain ⟨x,hx⟩ := hi
    obtain ⟨y,hy⟩ := hj
    obtain ⟨a,ha,_⟩ := hs i x hx
    obtain ⟨b,hb,_⟩ := hs j y hy
    exact hw i j ⟨a,ha⟩ ⟨b,hb⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := hw
    refine ⟨t,hsub ht, fun b => ih (fun _ hu => ⟨hsub hu.1,hu.2⟩) ?_ (h b)⟩
    intro i x hx
    obtain ⟨y,hy,he⟩ := hs i x hx.1
    exact ⟨y,⟨hy,(he t ht).symm.trans hx.2⟩, fun _ hu => he _ hu.1⟩

#print axioms transfer
end Adaptive

end StrategyPart

section AdaptiveTimePart

/-!
# Choosing a time before the answer

Each label has finitely many candidate pieces. A common answer can be
constant on pieces of at most one label at the chosen time. Thus only
intersections of constancy sets within a single label need to be tested.
-/

open Set TopologicalSpace
namespace Adaptive

def lastPart (A : Set ℝ) := {s ∈ A | (A ∩ Ioi s).Countable}

/-- The times with only countably many later choices form a countable set,
whether or not the menu of possible times is measurable. -/
theorem countable_last (A : Set ℝ) : (lastPart A).Countable := by
  let B := lastPart A
  let U := ⋃ s : B, Ioi s.val
  obtain ⟨T,hT,hU⟩ := isOpen_iUnion_countable (fun s : B => Ioi s.val)
    (fun _ => isOpen_Ioi)
  have hc : (B ∩ U).Countable := by
    refine Set.Countable.mono ?_ (hT.biUnion (fun s _ => s.property.2))
    intro x hx
    have h' : x ∈ ⋃ s ∈ T, Ioi s.val := by rw [hU]; exact hx.2
    obtain ⟨t,ht,hl⟩ := mem_iUnion₂.mp h'
    exact mem_iUnion₂.mpr ⟨t,ht,hx.1.1,hl⟩
  have he : (B \ U).Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with h|h|h
    · exact (hy.2 (mem_iUnion.mpr ⟨⟨x,hx.1⟩,h⟩)).elim
    · exact h
    · exact (hx.2 (mem_iUnion.mpr ⟨⟨y,hy.1⟩,h⟩)).elim
  refine Set.Countable.mono ?_ (hc.union he.countable)
  intro x hx
  by_cases h : x ∈ U
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨hx,h⟩

#print axioms countable_last

variable {ι X : Type*} [Countable ι]

theorem choose_time (W : Set ℝ) (A : ι → Set X) (parts : ι → Finset (Set X))
    (Y : ι → X → ℝ → ℝ) (hw : ¬W.Countable)
    (hparts : ∀ i, ∀ S ∈ parts i, S ⊆ A i ∧ S.Nonempty)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j,
      {s ∈ W | Y i x s = Y j y s}.Countable) :
    ∃ t ∈ W, ∀ b : ℝ, ∃ V ⊆ W, ¬V.Countable ∧ V ⊆ Ioi t ∧
      {i | ∃ S ∈ parts i, ∀ x ∈ S, Y i x t = b}.Subsingleton ∧
      ∀ i, ∀ S ∈ parts i, (∀ x ∈ S, Y i x t = b) →
        ∀ s ∈ V, ∀ x ∈ S, ∀ y ∈ S, Y i x s = Y i y s := by
  classical
  let clash (i j : ι) (S T : Set X) : Set ℝ :=
    {s ∈ W | i ≠ j ∧ ∀ x ∈ S, ∀ y ∈ T, Y i x s = Y j y s}
  let bad := ⋃ i, ⋃ j, ⋃ S ∈ parts i, ⋃ T ∈ parts j, clash i j S T
  have hbad : bad.Countable := by
    refine countable_iUnion fun i => countable_iUnion fun j =>
      (parts i).countable_toSet.biUnion fun S hS =>
      (parts j).countable_toSet.biUnion fun T hT => ?_
    by_cases hij : i = j
    · simp [clash, hij]
    obtain ⟨hs,x,hx⟩ := hparts i S hS
    obtain ⟨ht,y,hy⟩ := hparts j T hT
    refine Set.Countable.mono ?_ (hsep i j hij x (hs hx) y (ht hy))
    intro s h
    exact ⟨h.1,h.2.2 x hx y hy⟩
  let common (i : ι) (J : Finset (Set X)) : Set ℝ :=
    {s ∈ W | ∀ S ∈ J, ∀ x ∈ S, ∀ y ∈ S, Y i x s = Y i y s}
  let small := ⋃ i, ⋃ J ∈ (parts i).powerset, lastPart (common i J)
  have hsmall : small.Countable :=
    countable_iUnion fun i => (parts i).powerset.countable_toSet.biUnion fun J _ => countable_last _
  obtain ⟨t,ht,hout⟩ := Set.not_subset.mp
    (show ¬W ⊆ bad ∪ small ∪ lastPart W from
      fun h => hw (((hbad.union hsmall).union (countable_last W)).mono h))
  refine ⟨t,ht,fun b => ?_⟩
  let live : Set ι := {i | ∃ S ∈ parts i, ∀ x ∈ S, Y i x t = b}
  have hone : live.Subsingleton := by
    rintro i ⟨S,hS,hs⟩ j ⟨T,hT,hu⟩
    by_contra hij
    exact hout (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i,j,mem_iUnion₂.mpr ⟨S,hS,mem_iUnion₂.mpr
      ⟨T,hT,ht,hij,fun x hx y hy => (hs x hx).trans (hu y hy).symm⟩⟩⟩)))
  by_cases h : live.Nonempty
  · obtain ⟨i,hi⟩ := h
    let J := (parts i).filter fun S => ∀ x ∈ S, Y i x t = b
    have hJ : J ∈ (parts i).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have htJ : t ∈ common i J := by
      refine ⟨ht,fun S hS x hx y hy => ?_⟩
      have he := (Finset.mem_filter.mp hS).2
      exact (he x hx).trans (he y hy).symm
    have hlarge : ¬(common i J ∩ Ioi t).Countable := fun hc =>
      hout (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨J,hJ,htJ,hc⟩⟩)))
    refine ⟨common i J ∩ Ioi t,fun _ hs => hs.1.1,hlarge,inter_subset_right,hone,?_⟩
    intro j S hS hb s hs
    have he : j = i := hone (show j ∈ live from ⟨S,hS,hb⟩) hi
    subst j
    exact hs.1.2 S (Finset.mem_filter.mpr ⟨hS,hb⟩)
  · refine ⟨W ∩ Ioi t,inter_subset_left,fun hc => hout (Or.inr ⟨ht,hc⟩),
      inter_subset_right,hone,?_⟩
    exact fun i S hS hb => (h ⟨i,S,hS,hb⟩).elim

#print axioms choose_time
end Adaptive

end AdaptiveTimePart

section AdaptiveCorePart

/-!
# Reducing the candidate dimension before the final measurement

A component on which the answer is constant need not drop dimension.
On the restricted menu of future times a single representative makes
exactly the same predictions as every parameter on that component.
-/

open Set SampleHeight
noncomputable section
namespace Adaptive
variable {ι : Type*} [Countable ι] {d : ℕ}

def separated {X : Type*} (W : Set ℝ) (A : ι → Set X) (Y : ι → X → ℝ → ℝ) :=
  ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, {s ∈ W | Y i x s = Y j y s}.Countable

theorem final_time {X : Type*} {A : ι → Set X} {Y : ι → X → ℝ → ℝ}
    {W : Set ℝ} (hw : ¬W.Countable) (hf : ∀ i, (A i).Finite)
    (h : separated W A Y) : wins Y 1 A W := by
  let B := ⋃ i, ⋃ j, ⋃ x ∈ A i, ⋃ y ∈ A j, {s ∈ W | i ≠ j ∧ Y i x s = Y j y s}
  have hb : B.Countable := by
    refine countable_iUnion fun i => countable_iUnion fun j => (hf i).countable.biUnion ?_
    intro x hx
    refine (hf j).countable.biUnion ?_
    intro y hy
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using h i j hij x hx y hy
  obtain ⟨s,hs,hsB⟩ := not_subset.mp (fun hu => hw (hb.mono hu))
  refine ⟨s,hs,?_⟩
  intro b i j hi hj
  obtain ⟨x,hx,he⟩ := hi
  obtain ⟨y,hy,he'⟩ := hj
  by_contra hij
  exact hsB (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨x,hx,
    mem_iUnion₂.mpr ⟨y,hy,hs,hij,he.trans he'.symm⟩⟩⟩⟩)

def algebraic (Y : ι → Point d → ℝ → ℝ) :=
  ∀ i t b, ∃ p : Poly d, ∀ x, MvPolynomial.eval x p = 0 ↔ Y i x t = b

def active (parts : Finset (Set (Point d))) (p : Poly d) : Set (Point d) :=
  ⋃ S ∈ {S : Set (Point d) | S ∈ parts ∧ ∃ x ∈ S, MvPolynomial.eval x p ≠ 0},
    {x ∈ S | MvPolynomial.eval x p = 0}

theorem compress {A : Set (Point d)} {Y : Point d → ℝ → ℝ} {t b : ℝ} {V : Set ℝ}
    {parts : Finset (Set (Point d))} {p : Poly d}
    (hp : ∀ x, MvPolynomial.eval x p = 0 ↔ Y x t = b)
    (hs : ∀ S ∈ parts, S ⊆ A ∧ S.Nonempty)
    (hc : ∀ x ∈ A, ∃ S ∈ parts, x ∈ S)
    (he : ∀ S ∈ parts, (∀ x ∈ S, Y x t = b) → ∀ s ∈ V, ∀ x ∈ S, ∀ y ∈ S, Y x s = Y y s) :
    ∃ R : Set (Point d), R.Finite ∧ active parts p ∪ R ⊆ A ∧
      ∀ x ∈ A, Y x t = b → ∃ y ∈ active parts p ∪ R, ∀ s ∈ V, Y x s = Y y s := by
  classical
  let z (S : Set (Point d)) := if h : S ∈ parts then Classical.choose (hs S h).2 else 0
  have hz (S : Set (Point d)) (h : S ∈ parts) : z S ∈ S := by
    simpa only [z,dite_eq_left h] using Classical.choose_spec (hs S h).2
  refine ⟨z '' (parts : Set (Set (Point d))), parts.finite_toSet.image z,?_,?_⟩
  · rintro x (ha|⟨S,hS,rfl⟩)
    · obtain ⟨S,hS,hx⟩ := mem_iUnion₂.mp ha
      exact (hs S hS.1).1 hx.1
    · exact (hs S hS).1 (hz S hS)
  · intro x hx hxb
    obtain ⟨S,hS,hxS⟩ := hc x hx
    by_cases hcon : ∀ y ∈ S, Y y t = b
    · exact ⟨z S,Or.inr (mem_image_of_mem _ hS),fun s h => he S hS hcon s h x hxS _ (hz S hS)⟩
    push Not at hcon
    obtain ⟨u,hu,hne⟩ := hcon
    exact ⟨x,Or.inl (mem_iUnion₂.mpr ⟨S,⟨hS,u,hu,mt (hp u).mp hne⟩,hxS,(hp x).mpr hxb⟩),
      fun _ _ => rfl⟩

#print axioms final_time
#print axioms compress
end Adaptive

end
end AdaptiveCorePart

section AdaptiveCutPart

/-!
# Algebraic dimension control for adaptive questions

The input may be an arbitrary subset of the parameter space. A finite
cover by pieces is chosen before the question. Components on which the
answer is already forced have a finite answer set. Intersecting the other
components with the response equation increases the height lower bound.
-/

open Set MvPolynomial
noncomputable section
namespace SampleHeight

variable {d n : ℕ} {A B : Set (Point d)} {p : Ideal (Poly d)} {F : Poly d}

def vanishing (A : Set (Point d)) : Ideal (Poly d) :=
  ⨅ x ∈ A, pointIdeal x

def high (A : Set (Point d)) (n : ℕ) : Prop :=
  ∀ p : Ideal (Poly d), p.IsPrime → vanishing A ≤ p → (n : ℕ∞) ≤ p.height

theorem mem_vanishing : F ∈ vanishing A ↔ ∀ x ∈ A, eval x F = 0 := by
  simp only [vanishing,Ideal.mem_iInf,pointIdeal,RingHom.mem_ker]

theorem vanishing_le {x : Point d} (hx : x ∈ A) : vanishing A ≤ pointIdeal x :=
  iInf₂_le x hx

theorem high_zero (A : Set (Point d)) : high A 0 :=
  fun _ _ _ => by simp

theorem high_empty (n : ℕ) : high (∅ : Set (Point d)) n := by
  intro p hp he
  have htop : vanishing (∅ : Set (Point d)) = ⊤ := by simp [vanishing]
  rw [htop] at he
  exact (hp.ne_top (top_unique he)).elim

theorem high_mono (h : high A n) (ht : B ⊆ A) : high B n := by
  have hle : vanishing A ≤ vanishing B :=
    fun _ hf => mem_vanishing.mpr fun x hx => mem_vanishing.mp hf x (ht hx)
  exact fun p hp he => h p hp (hle.trans he)

theorem high_union (hA : high A n) (hB : high B n) : high (A ∪ B) n := by
  intro p hp he
  have hle : vanishing A ⊓ vanishing B ≤ vanishing (A ∪ B) := by
    intro f hf
    obtain ⟨ha,hb⟩ := Ideal.mem_inf.mp hf
    refine mem_vanishing.mpr fun x hx => ?_
    exact hx.elim (mem_vanishing.mp ha x) (mem_vanishing.mp hb x)
  exact (hp.inf_le.mp (hle.trans he)).elim (hA p hp) (hB p hp)

theorem high_biUnion {ι : Type*} {s : Set ι} {f : ι → Set (Point d)}
    (hs : s.Finite) (h : ∀ i ∈ s, high (f i) n) : high (⋃ i ∈ s, f i) n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (high_empty (d := d) n)
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact high_union (h a (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi))

/-- Freeze the first m coordinates. Its kernel is a prime ideal. -/
def freeze (x : Point d) (m : ℕ) : Poly d →+* Poly d :=
  eval₂Hom C (fun i => if i.val < m then C (x i) else X i)

theorem freeze_next (x : Point d) (m : ℕ) :
    (freeze x (m+1)).comp (freeze x m) = freeze x (m+1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,freeze,eval₂Hom_C]
  · intro i
    rw [RingHom.comp_apply]
    by_cases hi : i.val < m
    · have hi' : i.val < m+1 := by omega
      simp only [freeze,eval₂Hom_X',ite_eq_left hi,ite_eq_left hi',eval₂Hom_C]
    · simp only [freeze,eval₂Hom_X',ite_eq_right hi]

theorem freeze_strict (x : Point d) (m : ℕ) (hm : m < d) :
    RingHom.ker (freeze x m) < RingHom.ker (freeze x (m+1)) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [← freeze_next x m,RingHom.comp_apply,hf,map_zero]
  · let i : Fin d := ⟨m,hm⟩
    have hgood : X i - C (x i) ∈ RingHom.ker (freeze x (m+1)) := by
      rw [RingHom.mem_ker,map_sub,freeze,eval₂Hom_X',eval₂Hom_C,
        ite_eq_left (show i.val < m+1 from Nat.lt_succ_self m),sub_self]
    intro hle
    have hb := RingHom.mem_ker.mp (hle hgood)
    have hx : ¬i.val < m := lt_irrefl m
    rw [map_sub,freeze,eval₂Hom_X',ite_eq_right hx,eval₂Hom_C,sub_eq_zero] at hb
    have he := congrArg (eval (fun j : Fin d => x j + 1)) hb
    simp at he

theorem freeze_height (x : Point d) (m : ℕ) (hm : m ≤ d) :
    (m : ℕ∞) ≤ (RingHom.ker (freeze x m)).height := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : (RingHom.ker (freeze x m)).IsPrime := RingHom.ker_isPrime _
    have hq : (RingHom.ker (freeze x (m+1))).IsPrime := RingHom.ker_isPrime _
    rw [Nat.cast_add_one]
    exact (add_le_add_left (ih (by omega)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (freeze_strict x m hm))

theorem point_height_lower (x : Point d) : (d : ℕ∞) ≤ (pointIdeal x).height := by
  have he : (eval x).comp (freeze x d) = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,freeze,eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply,freeze,eval₂Hom_X',ite_eq_left i.isLt,eval_C,eval_X]
  refine (freeze_height x d le_rfl).trans (Ideal.height_mono ?_)
  intro f hf
  rw [RingHom.mem_ker] at hf
  change eval x f = 0
  exact (congrArg (fun h : Poly d →+* ℝ => h f) he.symm).trans
    (show eval x (freeze x d f) = 0 by rw [hf,map_zero])

theorem high_singleton (x : Point d) (hn : n ≤ d) : high {x} n := by
  intro p _ h
  have hle : pointIdeal x ≤ p := by simpa [vanishing] using h
  exact (ENat.natCast_le_natCast.mpr hn).trans
    ((point_height_lower x).trans (Ideal.height_mono hle))

theorem high_union_finite (h : high A n) (hf : B.Finite) (hn : n ≤ d) :
    high (A ∪ B) n := by
  apply high_union h
  have hB := high_biUnion (f := fun x : Point d => ({x} : Set (Point d)))
    hf (fun x _ => high_singleton x hn)
  simpa using hB

def components (A : Set (Point d)) : Set (Ideal (Poly d)) :=
  {p ∈ (vanishing A).minimalPrimes | relevant A p}

def piece (A : Set (Point d)) (p : Ideal (Poly d)) : Set (Point d) :=
  {x ∈ A | p ≤ pointIdeal x}

theorem components_finite (A : Set (Point d)) : (components A).Finite :=
  (vanishing A).finite_minimalPrimes_of_isNoetherianRing.subset fun _ hp => hp.1

theorem piece_nonempty (hp : p ∈ components A) : (piece A p).Nonempty := by
  obtain ⟨x,hx,hle⟩ := hp.2
  exact ⟨x,hx,hle⟩

theorem mem_piece {x : Point d} (hx : x ∈ A) : ∃ p ∈ components A, x ∈ piece A p := by
  have : (pointIdeal x).IsPrime := point_prime x
  obtain ⟨p,hp,hle⟩ := Ideal.exists_minimalPrimes_le (vanishing_le hx)
  exact ⟨p,⟨hp,x,hx,hle⟩,hx,hle⟩

theorem high_piece_cut (h : high A n) (hp : p ∈ components A)
    (hw : ∃ x ∈ piece A p, eval x F ≠ 0) :
    high {x ∈ piece A p | eval x F = 0} (n+1) := by
  intro q hq he
  have hprime : p.IsPrime := hp.1.1.1
  have hheight := h p hprime hp.1.1.2
  have hle : p ≤ q := by
    intro f hf
    exact he (mem_vanishing.mpr fun _ hx => RingHom.mem_ker.mp (hx.1.2 hf))
  have hF : F ∈ q := he (mem_vanishing.mpr fun _ hx => hx.2)
  obtain ⟨_,hx,hn⟩ := hw
  have hlt : p < q := lt_of_le_not_ge hle fun hle' =>
    hn (RingHom.mem_ker.mp (hx.2 (hle' hF)))
  rw [Nat.cast_add_one]
  exact (add_le_add_left hheight 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem high_cover (h : high A n) :
    ∃ parts : Finset (Set (Point d)),
      (∀ S ∈ parts, S ⊆ A ∧ S.Nonempty) ∧
      (∀ x ∈ A, ∃ S ∈ parts, x ∈ S) ∧
      ∀ P : Poly d, high (⋃ S ∈ {S : Set (Point d) | S ∈ parts ∧ ∃ x ∈ S, eval x P ≠ 0},
        {x ∈ S | eval x P = 0}) (n+1) := by
  classical
  let parts := ((components_finite A).image (piece A)).toFinset
  have hm (S : Set (Point d)) : S ∈ parts ↔ ∃ p ∈ components A, piece A p = S :=
    Set.Finite.mem_toFinset _
  refine ⟨parts,?_,?_,?_⟩
  · intro S hS
    obtain ⟨_,hp,rfl⟩ := (hm S).mp hS
    exact ⟨fun _ hx => hx.1,piece_nonempty hp⟩
  · intro x hx
    obtain ⟨p,hp,hx⟩ := mem_piece hx
    exact ⟨piece A p,(hm _).mpr ⟨p,hp,rfl⟩,hx⟩
  · intro P
    refine high_biUnion ((parts.finite_toSet).subset (fun _ h => h.1)) ?_
    intro S hS
    obtain ⟨_,hp,rfl⟩ := (hm S).mp hS.1
    exact high_piece_cut h hp hS.2

theorem point_unique {x y : Point d} (h : pointIdeal x ≤ pointIdeal y) : x = y := by
  funext i
  have hf : X i - C (x i) ∈ pointIdeal x := by simp [pointIdeal, RingHom.mem_ker]
  have he := RingHom.mem_ker.mp (h hf)
  simpa [sub_eq_zero,eq_comm] using he

theorem high_finite (h : high A d) : A.Finite := by
  have one (p : Ideal (Poly d)) (hp : p ∈ components A) : (piece A p).Subsingleton := by
    have hprime : p.IsPrime := hp.1.1.1
    have ht := h p hprime hp.1.1.2
    have he (x : Point d) (hx : x ∈ piece A p) : pointIdeal x ≤ p := by
      have : (pointIdeal x).IsPrime := point_prime x
      by_contra hn
      have hlt := lt_of_le_not_ge hx.2 hn
      have hb : ((d+1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
        rw [Nat.cast_add_one]
        exact (add_le_add_left ht 1).trans
          ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (point_height x))
      exact Nat.not_succ_le_self d (ENat.natCast_le_natCast.mp hb)
    exact fun x hx _ hy => point_unique ((he x hx).trans hy.2)
  refine ((components_finite A).biUnion fun p hp => (one p hp).finite).subset ?_
  intro x hx
  obtain ⟨p,hp,hmem⟩ := mem_piece hx
  exact mem_iUnion₂.mpr ⟨p,hp,hmem⟩

#print axioms mem_vanishing
#print axioms vanishing_le
#print axioms high_zero
#print axioms high_empty
#print axioms high_mono
#print axioms high_union
#print axioms high_biUnion
#print axioms freeze_next
#print axioms freeze_strict
#print axioms freeze_height
#print axioms point_height_lower
#print axioms high_singleton
#print axioms high_union_finite
#print axioms components_finite
#print axioms piece_nonempty
#print axioms mem_piece
#print axioms high_piece_cut
#print axioms high_cover
#print axioms point_unique
#print axioms high_finite

end SampleHeight

end
end AdaptiveCutPart

section PolicyPart

/-!
# Adaptive recovery in d+1 scalar queries

All answer fibres are polynomial zero sets in d real parameters.
The admissible time menu may be any uncountable set. At a constant
answer, restricting the future menu permits exact compression to one
representative per constant component.
-/

open Set SampleHeight
noncomputable section
namespace Adaptive
variable {ι : Type*} [Countable ι] {d : ℕ}

theorem remaining {Y : ι → Point d → ℝ → ℝ} (halg : algebraic Y)
    {n m : ℕ} (hn : n+m=d)
    {A : ι → Set (Point d)} (hr : ∀ i, high (A i) n)
    {W : Set ℝ} (hw : ¬W.Countable) (hs : separated W A Y) :
    wins Y (m+1) A W := by
  classical
  induction m generalizing A W n with
  | zero =>
    rw [Nat.add_zero] at hn
    rw [hn] at hr
    exact final_time hw (fun i => high_finite (hr i)) hs
  | succ m ih =>
    choose parts hp hc hcut using fun i => high_cover (hr i)
    obtain ⟨t,ht,htb⟩ := choose_time W A parts Y hw hp hs
    refine ⟨t,ht,?_⟩
    intro b
    obtain ⟨V,hsub,hv,hnv,_,hagree⟩ := htb b
    choose p hp' using fun i => halg i t b
    choose R hfin hinc hrep using fun i =>
      compress (hp' i) (hp i) (hc i) (hagree i)
    let B (i : ι) := active (parts i) (p i) ∪ R i
    have hB (i : ι) : high (B i) (n+1) :=
      high_union_finite (hcut i (p i)) (hfin i) (by omega)
    have hsep : separated V B Y := by
      intro i j hij x hx y hy
      refine Set.Countable.mono ?_ (hs i j hij x (hinc i hx) y (hinc j hy))
      intro s h
      exact ⟨hsub h.1,h.2⟩
    have hstep := ih (n := n+1) (by omega) hB hv hsep
    refine transfer (fun s h => ⟨hsub h,hnv h⟩)
      (fun i x hx => hrep i x hx.1 hx.2) hstep

theorem queries {Y : ι → Point d → ℝ → ℝ} (halg : algebraic Y)
    {A : ι → Set (Point d)} {W : Set ℝ} (hw : ¬W.Countable) (hs : separated W A Y) :
    wins Y (d+1) A W :=
  remaining halg (n := 0) (zero_add d) (fun _ => high_zero _) hw hs

#print axioms remaining
#print axioms queries
end Adaptive

namespace AxisSamples
open Adaptive MvPolynomial

def answer (Q : Coeff ℝ) (p : Point 2) : ℝ :=
  quad Q (numer (p 0) (p 1)) / (denom (p 0) (p 1))^2

theorem algebraic_answer (Q : Coeff ℝ) (b : ℝ) :
    ∃ P : Poly 2, ∀ x, eval x P = 0 ↔ answer Q x = b := by
  let v : Vector (Poly 2) := numer (X 0) (X 1)
  refine ⟨quad (fun i j => C (Q i j)) v - C b * (denom (X 0) (X 1))^2, ?_⟩
  intro x
  have h (i : Fin 3) : eval x (v i) = numer (x 0) (x 1) i := by
    fin_cases i <;> simp [v,numer]
  unfold answer
  rw [div_eq_iff (pow_ne_zero 2 (denom_pos _ _).ne'),map_sub,sub_eq_zero]
  simp [quad,h,denom]

theorem answer_covers (u : Vector ℝ) (hu : unit u) :
    ∃ p : Point 2, ∀ Q : Coeff ℝ, answer Q p = quad Q u := by
  obtain ⟨a,b,h⟩ := stereographic u hu
  refine ⟨![a,b],fun Q => ?_⟩
  change quad Q (numer a b) / (denom a b)^2 = _
  rw [h,mul_div_cancel_left₀ _ (pow_ne_zero 2 (denom_pos a b).ne')]

#print axioms algebraic_answer
#print axioms answer_covers

theorem three {ι : Type*} [Countable ι] (G : Apparatus ι) {W : Set ℝ}
    (hw : ¬W.Countable) (hs : G.separate W) :
    wins G.read 3 (fun _ => {u | unit u}) W := by
  let Y (i : ι) (p : Point 2) (s : ℝ) := answer (G.Q i s) p
  let A (i : ι) := {p : Point 2 | ∃ u, unit u ∧ ∀ s, G.read i u s = Y i p s}
  have halg : algebraic Y := fun i t b => algebraic_answer (G.Q i t) b
  have hsep : separated W A Y := by
    rintro i j hij p ⟨u,hu,he⟩ q ⟨v,hv,hf⟩
    have hd := isolated_countable (W := W) (f := fun s => G.read i u s - G.read j v s)
      (fun t ht => (hs i j hij u v hu hv t ht).mono fun _ h => sub_ne_zero.mpr h)
    apply Set.Countable.mono _ hd
    intro s h
    exact ⟨h.1,sub_eq_zero.mpr ((he s).trans (h.2.trans (hf s).symm))⟩
  refine transfer (Subset.refl W) ?_ (queries halg hw hsep)
  intro i u hu
  obtain ⟨p,hp⟩ := answer_covers u hu
  have he (s : ℝ) : G.read i u s = Y i p s := (G.read_eq i u s).trans (hp _).symm
  exact ⟨p,⟨u,hu,he⟩,fun s _ => he s⟩

#print axioms three
end AxisSamples

end
end PolicyPart

section AdaptiveSharpPart

/-!
# Two exact adaptive queries can fail for trace-free quadratic signals

Consider the first matrix of the fixed-schedule example against the
zero matrix. An adversary answers zero twice. After the second time has
been selected, a single fixed unit axis realizes both answers under
either label. The construction permits a common positive multiplier.
These are abstract signals, with no claim of vacuum realization.
-/

open Set AxisSamples
noncomputable section
namespace AdaptiveSharp

def matrix (φ : ℝ → ℝ) (b : Bool) (t : ℝ) : Coeff ℝ :=
  if b then AxisSharp.scaled (φ t) (AxisSharp.left t) else 0

def signal (Q : Bool → ℝ → Coeff ℝ) (b : Bool) (z : Vector ℝ) (t : ℝ) : ℝ :=
  quad (Q b t) z

theorem zero_quad (z : Vector ℝ) : quad (0 : Coeff ℝ) z = 0 := by
  simp [quad]

theorem left_quad (z : Vector ℝ) (t : ℝ) :
    quad (AxisSharp.left t) z =
      z 0 * z 2 + z 1 * z 2 * t + AxisSharp.lead z * t^4 := by
  have hz : quad (AxisSharp.right t) (0 : Vector ℝ) = 0 := by simp [quad]
  simpa [hz] using AxisSharp.gap z (0 : Vector ℝ) t

/-- The formula is valid even if the two query times agree. -/
theorem two_zero (s t : ℝ) :
    ∃ z : Vector ℝ, unit z ∧ quad (AxisSharp.left s) z = 0 ∧
      quad (AxisSharp.left t) z = 0 := by
  let a := s*t*(s^2+s*t+t^2)
  let b := -(s^3+s^2*t+s*t^2+t^3)
  obtain ⟨z,hz,_,_,ha,hb⟩ := AxisSharp.first_axis a b
  refine ⟨z,hz,?_,?_⟩
  · rw [left_quad,ha,hb]
    unfold a b
    ring
  · rw [left_quad,ha,hb]
    unfold a b
    ring

theorem valid (φ : ℝ → ℝ) (b : Bool) (t : ℝ) :
    AxisSharp.valid (matrix φ b t) := by
  cases b
  · simp [matrix,AxisSharp.valid]
  · exact AxisSharp.valid_scaled (AxisSharp.trace_free t).1 (φ t)

theorem finite_left {φ : ℝ → ℝ} {W : Set ℝ} (hp : ∀ t ∈ W, 0 < φ t)
    {z : Vector ℝ} (hz : unit z) (w : Vector ℝ) :
    {t ∈ W | signal (matrix φ) true z t = signal (matrix φ) false w t}.Finite := by
  refine (AxisSharp.finite (w := (0 : Vector ℝ)) hz).subset ?_
  rintro t ⟨ht,he⟩
  change quad (AxisSharp.scaled (φ t) (AxisSharp.left t)) z = quad (0 : Coeff ℝ) w at he
  rw [AxisSharp.quad_scaled,zero_quad] at he
  have hh : quad (AxisSharp.left t) z = 0 := (mul_eq_zero.mp he).resolve_left (hp t ht).ne'
  change quad (AxisSharp.left t) z = quad (AxisSharp.right t) (0 : Vector ℝ)
  rw [hh]
  simp [quad]

theorem finite_pairs {φ : ℝ → ℝ} {W : Set ℝ} (hp : ∀ t ∈ W, 0 < φ t)
    {i j : Bool} (hne : i ≠ j) {z w : Vector ℝ} (hz : unit z) (hw : unit w) :
    {t ∈ W | signal (matrix φ) i z t = signal (matrix φ) j w t}.Finite := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact (finite_left hp hw z).subset fun _ h => ⟨h.1,h.2.symm⟩
  · exact finite_left hp hz w
  · exact (hne rfl).elim

theorem both_zero (φ : ℝ → ℝ) (s t : ℝ) :
    ∃ z : Vector ℝ, unit z ∧ ∀ b : Bool,
      signal (matrix φ) b z s = 0 ∧ signal (matrix φ) b z t = 0 := by
  obtain ⟨z,hz,hs,ht⟩ := two_zero s t
  refine ⟨z,hz,?_⟩
  rintro (_ | _)
  · exact ⟨zero_quad z, zero_quad z⟩
  · simp [signal,matrix,AxisSharp.quad_scaled,hs,ht]

theorem two_fail (φ : ℝ → ℝ) (W : Set ℝ) :
    ¬ Adaptive.wins (signal (matrix φ)) 2 (fun _ => {z | unit z}) W := by
  intro h
  obtain ⟨s,_,hs⟩ := h
  obtain ⟨t,_,ht⟩ := hs 0
  obtain ⟨z,hz,hpair⟩ := both_zero φ s t
  have he : true = false := ht 0 true false
    ⟨z,⟨hz,(hpair true).1⟩,(hpair true).2⟩
    ⟨z,⟨hz,(hpair false).1⟩,(hpair false).2⟩
  exact Bool.noConfusion he

theorem sharp (W : Set ℝ) (φ : ℝ → ℝ) (hp : ∀ t ∈ W, 0 < φ t) :
    ∃ Q : Bool → ℝ → Coeff ℝ, (∀ i t, AxisSharp.valid (Q i t)) ∧
      (∀ i j, i ≠ j → ∀ z w, unit z → unit w →
        {t ∈ W | signal Q i z t = signal Q j w t}.Finite) ∧
      ¬ Adaptive.wins (signal Q) 2 (fun _ => {z | unit z}) W :=
  ⟨matrix φ,valid φ,fun _ _ h _ _ hz hw => finite_pairs hp h hz hw,two_fail φ W⟩

#print axioms zero_quad
#print axioms left_quad
#print axioms two_zero
#print axioms valid
#print axioms finite_left
#print axioms finite_pairs
#print axioms both_zero
#print axioms two_fail
#print axioms sharp

end AdaptiveSharp

end
end AdaptiveSharpPart
