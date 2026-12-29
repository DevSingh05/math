import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Restricting a space of finite linear relations to translated windows.
The coordinates tested on the original space need only separate points.
A coordinate is visible through a window if it factors through restriction.
Only equations near the edges of the window need to be imposed afterwards. -/
namespace Strip
open Finset Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- Extract independent coordinates from an arbitrary separating family. -/
theorem pivots {ι : Type} [Fintype ι] (p : ι → Dual K V)
    (sep : ∀ x : V, (∀ i, p i x = 0) → x = 0) :
    ∃ a : Fin (finrank K V) → ι, LinearIndependent K (p ∘ a) := by
  classical
  have hbot : (Submodule.span K (Set.range p)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact sep x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx (p i)
        (Submodule.subset_span (Set.mem_range_self i))
  have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span K (Set.range p))
  rw [hbot, finrank_bot, add_zero] at hr
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K p
  let _ : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = finrank K V := by
    rw [← finrank_span_eq_card hi, hs, hr]
  let e : Fin (finrank K V) ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨a ∘ e, hi.comp e e.injective⟩

omit [FiniteDimensional K V] in
/-- The restricted rank pays for every visible independent coordinate. -/
theorem rank_of_visible {ι : Type} [Fintype ι] (p : ι → Dual K V)
    (hi : LinearIndependent K p) (R : V →ₗ[K] W)
    (hv : ∀ i, p i ∈ LinearMap.range R.dualMap) :
    Fintype.card ι ≤ finrank K (LinearMap.range R) := by
  let q : ι → LinearMap.range R.dualMap := fun i => ⟨p i, hv i⟩
  have hq : LinearIndependent K q :=
    LinearIndependent.of_comp (LinearMap.range R.dualMap).subtype hi
  rw [← R.finrank_range_dualMap_eq_finrank_range]
  exact hq.fintype_card_le_finrank

/-- A double count of the pivots over all translations. -/
theorem rank_sum {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (p : ι → Dual K V)
    (sep : ∀ x : V, (∀ i, p i x = 0) → x = 0) (R : β → V →ₗ[K] W)
    (seen : β → Finset ι)
    (visible : ∀ b i, i ∈ seen b → p i ∈ LinearMap.range (R b).dualMap)
    (m : ℕ) (hits : ∀ i, m ≤ ∑ b, if i ∈ seen b then 1 else 0) :
    finrank K V * m ≤ ∑ b, finrank K (LinearMap.range (R b)) := by
  classical
  obtain ⟨a, ha⟩ := pivots p sep
  have localBound (b : β) : (∑ j, if a j ∈ seen b then 1 else 0) ≤
      finrank K (LinearMap.range (R b)) := by
    let s := univ.filter fun j => a j ∈ seen b
    have h := rank_of_visible ((p ∘ a) ∘ (Subtype.val : ↥s → _))
      (ha.comp _ Subtype.val_injective) (R b)
      (fun j => visible b _ (mem_filter.mp j.property).2)
    simpa only [Fintype.card_coe, sum_boole, Nat.cast_id, s] using h
  calc
    _ = ∑ _j : Fin (finrank K V), m := by simp
    _ ≤ ∑ j, ∑ b, if a j ∈ seen b then 1 else 0 :=
      sum_le_sum fun j _ => hits (a j)
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun b _ => localBound b

omit [FiniteDimensional K W] in
/-- If the total number of new equations is smaller than the total rank,
some window contains a nonzero solution of all its new equations. -/
theorem survivor {β : Type} [Fintype β] (R : β → V →ₗ[K] W)
    (J : β → Type) [∀ b, Fintype (J b)] (tests : ∀ b, W →ₗ[K] (J b → K))
    (hlt : ∑ b, Fintype.card (J b) < ∑ b, finrank K (LinearMap.range (R b))) :
    ∃ b x, R b x ≠ 0 ∧ tests b (R b x) = 0 := by
  have h : ∃ b, Fintype.card (J b) < finrank K (LinearMap.range (R b)) := by
    by_contra! bad
    exact hlt.not_ge (sum_le_sum fun b _ => bad b)
  obtain ⟨b,hb⟩ := h
  let F := (tests b).comp (LinearMap.range (R b)).subtype
  have hker : LinearMap.ker F ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [finrank_pi] using hb)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨x,hx⟩ := v.property
  refine ⟨b,x,?_⟩
  rw [hx]
  exact ⟨fun e => hne (Subtype.ext e), LinearMap.mem_ker.mp hv⟩

variable {ι β Ω Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Fintype Ω] [Fintype Γ] [DecidableEq Γ]

omit [Fintype ι] in
/-- The translates seeing a given input coordinate are indexed by the sites
of the window. Here integer positions are measured in mesh units. -/
theorem translations (seen : β → Finset ι) (pos : ι → ℤ) (shift : β → ℤ) (site : Ω → ℤ)
    (hi : Function.Injective site)
    (cover : ∀ i j, ∃ b, shift b + site j = pos i ∧ i ∈ seen b) (i : ι) :
    Fintype.card Ω ≤ ∑ b, if i ∈ seen b then 1 else 0 := by
  choose t ht hseen using cover i
  let f : Ω → {b // i ∈ seen b} := fun j => ⟨t j, hseen j⟩
  have hf : Function.Injective f := by
    intro j k h
    apply hi
    have eq : t j = t k := congrArg Subtype.val h
    exact add_left_cancel ((ht j).trans (ht k).symm |>.trans (by rw [eq]))
  simpa only [Fintype.card_subtype, sum_boole, Nat.cast_id] using
    Fintype.card_le_of_injective f hf

/-- For each position of the enlarged boundary, the only translations
charged are those taking it to an allowed output coordinate. -/
theorem boundary (shift : β → ℤ) (hi : Function.Injective shift)
    (site : Γ → ℤ) (edge : β → Finset Γ) (out : Finset ℤ)
    (valid : ∀ b j, j ∈ edge b → shift b + site j ∈ out) :
    ∑ b, Fintype.card ↥(edge b) ≤ Fintype.card Γ * out.card := by
  calc
    _ = ∑ b, ∑ j, if j ∈ edge b then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro b _
      simp
    _ = ∑ j, ∑ b, if j ∈ edge b then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _j : Γ, out.card := by
      apply sum_le_sum
      intro j _
      let f : {b // j ∈ edge b} → ↥out := fun b =>
        ⟨shift b.1 + site j, valid b.1 j b.2⟩
      have hf : Function.Injective f := by
        intro b c h
        apply Subtype.ext
        apply hi
        exact add_right_cancel (show shift b.1 + site j = shift c.1 + site j
          from congrArg Subtype.val h)
      simpa only [Fintype.card_subtype, Fintype.card_coe, sum_boole, Nat.cast_id] using
        Fintype.card_le_of_injective f hf
    _ = _ := by simp

/-- Finite strip argument. A relation space V is observed in windows by R.
The interior equations are assumed through the choice of V and R. The only
new equations on each restricted array have indices in its active boundary. -/
theorem strip (p : ι → Dual K V) (sep : ∀ x : V, (∀ i, p i x = 0) → x = 0)
    (R : β → V →ₗ[K] W) (seen : β → Finset ι)
    (visible : ∀ b i, i ∈ seen b → p i ∈ LinearMap.range (R b).dualMap)
    (pos : ι → ℤ) (shift : β → ℤ) (site : Ω → ℤ)
    (hshift : Function.Injective shift) (hsite : Function.Injective site)
    (cover : ∀ i j, ∃ b, shift b + site j = pos i ∧ i ∈ seen b)
    (side : Γ → ℤ) (edge : β → Finset Γ) (out : Finset ℤ)
    (valid : ∀ b j, j ∈ edge b → shift b + side j ∈ out)
    (tests : ∀ b, W →ₗ[K] (↥(edge b) → K))
    (budget : Fintype.card Γ * out.card < finrank K V * Fintype.card Ω) :
    ∃ b x, R b x ≠ 0 ∧ tests b (R b x) = 0 := by
  have low := rank_sum p sep R seen visible _
    (translations seen pos shift site hsite cover)
  have high := boundary shift hshift side edge out valid
  exact survivor R (fun b => ↥(edge b)) tests
    (lt_of_le_of_lt high (lt_of_lt_of_le budget low))

section Convolution
variable {A : Type} [AddCommGroup A] [DecidableEq A]

/-- Coordinate of the denominator (false) or numerator (true), extended
by zero from the finite window. -/
noncomputable def readAt (box : Finset A) (v : A) (j : Bool) :
    (↥box → Bool → K) →ₗ[K] K :=
  if hv : v ∈ box then ((LinearMap.proj j : (Bool → K) →ₗ[K] K).comp
    (LinearMap.proj (⟨v,hv⟩ : ↥box) : (↥box → Bool → K) →ₗ[K] (Bool → K))) else 0

/-- A translated section of a pair of arrays satisfying the one-dimensional
convolution identity also satisfies the full planar identity on every output
in the designated strip, provided the edge budget is small enough. -/
theorem convolution (box fringe support : Finset A) (input out : Finset ℤ)
    (proj : A →+ ℤ) (hinj : Function.Injective (fun j : ↥box => proj j.1))
    (fr : ∀ v ∉ fringe, ∀ e ∈ support, (v-e ∈ box ↔ v ∈ box))
    (coef : Bool → ℤ → Dual K V) (a : A → K)
    (sep : ∀ x : V, (∀ j i, i ∈ input → coef j i x = 0) → x = 0)
    (eq : ∀ x : V, ∀ t ∈ out,
      (∑ e ∈ support, a e * coef false (t - proj e) x) = coef true t x)
    (budget : fringe.card * out.card < finrank K V * box.card) :
    ∃ (b : ℤ) (x : V), let y := fun (v : A) (j : Bool) =>
        if v ∈ box then coef j (b + proj v) x else 0
      (∃ v j, y v j ≠ 0) ∧
        ∀ v, b + proj v ∈ out → (∑ e ∈ support, a e * y (v-e) false) = y v true := by
  classical
  let moves := (input ×ˢ box).image (fun z => z.1 - proj z.2)
  let pos : Bool × ↥input → ℤ := fun i => i.2.1
  let p : Bool × ↥input → Dual K V := fun i => coef i.1 (pos i)
  let R : ↥moves → V →ₗ[K] (↥box → Bool → K) :=
    fun b => LinearMap.pi fun v => LinearMap.pi fun j => coef j (b.1 + proj v.1)
  let seen := fun b : ↥moves =>
    univ.filter fun i : Bool × ↥input => ∃ v : ↥box, b.1 + proj v.1 = pos i
  let edge := fun b : ↥moves =>
    univ.filter fun v : ↥fringe => b.1 + proj v.1 ∈ out
  let tests : ∀ b : ↥moves, (↥box → Bool → K) →ₗ[K] (↥(edge b) → K) :=
    fun b => LinearMap.pi fun v =>
      (∑ e ∈ support, a e • readAt box (v.1.1 - e) false) - readAt box v.1.1 true
  have sep' : ∀ x : V, (∀ i, p i x = 0) → x = 0 :=
    fun x h => sep x fun j i hi => h (j,⟨i,hi⟩)
  have visible : ∀ b i, i ∈ seen b → p i ∈ LinearMap.range (R b).dualMap := by
    intro b i hi
    obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
    refine ⟨(LinearMap.proj i.1 : (Bool → K) →ₗ[K] K).comp
      (LinearMap.proj v : (↥box → Bool → K) →ₗ[K] (Bool → K)), ?_⟩
    change coef i.1 (b.1 + proj v.1) = coef i.1 (pos i)
    rw [hv]
  have cover : ∀ i (v : ↥box), ∃ b : ↥moves, b.1 + proj v.1 = pos i ∧ i ∈ seen b := by
    intro i v
    have hm : pos i - proj v.1 ∈ moves :=
      mem_image.mpr ⟨(pos i, v.1),mem_product.mpr ⟨i.2.2,v.2⟩,rfl⟩
    exact ⟨⟨_,hm⟩,sub_add_cancel _ _,mem_filter.mpr ⟨mem_univ _,v,sub_add_cancel _ _⟩⟩
  obtain ⟨b,x,hne,hpass⟩ := strip p sep' R seen visible pos
    Subtype.val (fun j : ↥box => proj j.1) Subtype.val_injective hinj cover
    (fun j : ↥fringe => proj j.1) edge out (fun _ _ h => (mem_filter.mp h).2)
    tests (by simpa only [Fintype.card_coe] using budget)
  refine ⟨b.1,x,?_,?_⟩
  · by_contra! bad
    apply hne
    funext v j
    have h := bad v.1 j
    rw [if_pos v.2] at h
    exact h
  · intro v hv
    by_cases he : v ∈ fringe
    · have ht := congrFun hpass (⟨⟨v,he⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩ : ↥(edge b))
      change ((∑ e ∈ support, a e • readAt (K := K) box (v-e) false) -
        readAt (K := K) box v true) (R b x) = 0 at ht
      rw [LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] at ht
      have read (u : A) (j : Bool) : readAt box u j (R b x) =
          if u ∈ box then coef j (b.1 + proj u) x else 0 := by
        unfold readAt
        by_cases hu : u ∈ box
        · rw [dif_pos hu, if_pos hu]
          rfl
        · rw [dif_neg hu, if_neg hu]
          rfl
      simpa only [LinearMap.smul_apply, smul_eq_mul, read] using ht
    · dsimp only
      by_cases h : v ∈ box
      · rw [if_pos h, ← eq x _ hv]
        apply sum_congr rfl
        intro e eh
        rw [if_pos ((fr v he e eh).mpr h), map_sub, add_sub_assoc]
      · rw [if_neg h]
        exact sum_eq_zero fun e eh => by
          rw [if_neg (mt (fr v he e eh).mp h), mul_zero]
end Convolution

section Parameter
open Polynomial Matrix

/-- After denominators are cleared, a fixed rectangular system with a
nontrivial kernel at infinitely many parameters has a nontrivial kernel
over the field of rational functions (or any field receiving the ring).
We use a full set of independent rows if the conclusion fails. -/
theorem specialize {R F : Type*} [Field R] [Field F] {rows cols : Type}
    [Fintype rows] [Fintype cols]
    (A : Matrix rows cols R[X]) (f : R[X] →+* F)
    (S : Set R) (many : S.Infinite)
    (solutions : ∀ t ∈ S, ∃ x : cols → R, x ≠ 0 ∧
      ∀ i, ∑ j, (A i j).eval t * x j = 0) :
    ∃ x : cols → F, x ≠ 0 ∧ ∀ i, ∑ j, f (A i j) * x j = 0 := by
  classical
  by_contra fail
  let p : rows → Dual F (cols → F) := fun i => ∑ j,
    f (A i j) • (LinearMap.proj j : (cols → F) →ₗ[F] F)
  have apply_p (i : rows) (x : cols → F) : p i x = ∑ j, f (A i j) * x j := by
    simp [p, LinearMap.sum_apply]
  have sep : ∀ x, (∀ i, p i x = 0) → x = 0 := by
    intro x hx
    by_contra hne
    exact fail ⟨x,hne,fun i => (apply_p i x).symm.trans (hx i)⟩
  obtain ⟨a,ha⟩ := pivots p sep
  let e : cols ≃ Fin (finrank F (cols → F)) :=
    Fintype.equivFinOfCardEq (finrank_pi F).symm
  let B : Matrix cols cols R[X] := Matrix.of fun i j => A (a (e i)) j
  have hd : B.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply many.mono
    intro t ht
    obtain ⟨x,hx,he⟩ := solutions t ht
    change (Polynomial.evalRingHom t) B.det = 0
    rw [RingHom.map_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,funext fun i => he (a (e i))⟩
  have hz : (f.mapMatrix B).det = 0 := by rw [← RingHom.map_det,hd,map_zero]
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hp : Submodule.span F (Set.range (p ∘ a)) = ⊤ :=
    ha.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Subspace.dual_finrank_eq])
  have hz' : ∀ i, p (a i) x = 0 := by
    intro i
    rw [apply_p]
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  have hall : Submodule.span F (Set.range (p ∘ a)) ≤
      LinearMap.ker (Dual.eval F (cols → F) x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz' i
  rw [hp] at hall
  exact hx (funext fun j =>
    hall (show (LinearMap.proj j : Dual F (cols → F)) ∈ ⊤ from Submodule.mem_top))

end Parameter

section Geometry

/-- After clearing the mesh denominator, take a square of odd side. -/
def square (m : ℕ) : Finset (ℤ × ℤ) := Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m
def band (m r : ℕ) := square (m+r) \ square (m-r)

theorem square_size (m : ℕ) : (square m).card = (2*m+1)^2 := by
  have h : (Icc (-(m:ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc]; omega
  rw [square, card_product, h, pow_two]

theorem band_size {m r : ℕ} (hr : r ≤ m) :
    (band m r).card = 8*r*(2*m+1) := by
  have h : square (m-r) ⊆ square (m+r) := by
    rintro ⟨x,y⟩
    simp only [square, mem_product, mem_Icc]
    omega
  rw [band, card_sdiff_of_subset h, square_size, square_size]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left]
  have id : (2*(r+d+r)+1)^2 = (2*d+1)^2 + 8*r*(2*(r+d)+1) := by ring
  rw [id,Nat.add_sub_cancel_left]

theorem off_band {m r : ℕ} (hr : r ≤ m) {v e : ℤ × ℤ} (hv : v ∉ band m r)
    (he : e ∈ square r) : v-e ∈ square m ↔ v ∈ square m := by
  rcases v with ⟨x,y⟩
  rcases e with ⟨u,w⟩
  simp only [band, square, mem_sdiff, mem_product, mem_Icc, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem square_budget {m r n b : ℕ} (hr : r ≤ m)
    (h : 8*r*b < n*(2*m+1)) :
    (band m r).card * b < n * (square m).card := by
  rw [band_size hr, square_size, pow_two, ← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)

/-- A sufficient numerical condition for the square-window construction,
with one unit of cost for each boundary output equation. -/
theorem square_convolution {m r : ℕ} (hr : r ≤ m)
    (support : Finset (ℤ × ℤ)) (hs : support ⊆ square r) (input out : Finset ℤ)
    (proj : (ℤ × ℤ) →+ ℤ) (hinj : Function.Injective (fun j : ↥(square m) => proj j.1))
    (coef : Bool → ℤ → Dual K V) (a : ℤ × ℤ → K)
    (sep : ∀ x : V, (∀ j i, i ∈ input → coef j i x = 0) → x = 0)
    (eq : ∀ x : V, ∀ t ∈ out,
      (∑ e ∈ support, a e * coef false (t - proj e) x) = coef true t x)
    (budget : 8*r*out.card < finrank K V * (2*m+1)) :
    ∃ (b : ℤ) (x : V), let y := fun (v : ℤ × ℤ) (j : Bool) =>
        if (v ∈ (square m)) then coef j (b + proj v) x else 0
      (∃ v j, y v j ≠ 0) ∧
        ∀ v, b + proj v ∈ out → (∑ e ∈ support, a e * y (v-e) false) = y v true := by
  exact convolution (square m) (band m r) support input out proj hinj
    (fun _ hv _ he => off_band hr hv (hs he)) coef a sep eq (square_budget hr budget)

end Geometry

#print axioms pivots
#print axioms rank_of_visible
#print axioms rank_sum
#print axioms survivor
#print axioms translations
#print axioms boundary
#print axioms strip
#print axioms convolution
#print axioms specialize
#print axioms square_size
#print axioms band_size
#print axioms off_band
#print axioms square_budget
#print axioms square_convolution
end Strip
