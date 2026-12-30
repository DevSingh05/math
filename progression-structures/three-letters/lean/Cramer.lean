import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.ByContra

/-! An alternative to stabilizing spans in the last paragraph of the strip
argument. Eliminate one column at a time by two-row minors. Comparing
relations at different precisions ensures the new row is nonzero unless
an exact relation has already appeared.

Use the group of exponents of x,z, collecting all y and parameter
coefficients in a domain. Weight is injective on this group. -/
namespace Cramer
open Finset
open scoped Pointwise
variable {A k ι : Type*} [AddCommGroup A] [CommRing k]

/-- The region of allowed weights of a Laurent polynomial. -/
def strip (w : A →+ ℝ) (B : ℝ) (p : AddMonoidAlgebra k A) : Prop :=
  ∀ i ∈ p.coeff.support, 0 ≤ w i ∧ w i ≤ B

/-- A series has only finitely many nonzero terms below each cutoff. -/
def finiteBelow (w : A →+ ℝ) (f : A → k) : Prop :=
  ∀ h : ℝ, {i | w i < h ∧ f i ≠ 0}.Finite

def precise (w : A →+ ℝ) (h : ℝ) (f : A → k) : Prop :=
  ∀ i, w i < h → f i = 0

noncomputable def act (p : AddMonoidAlgebra k A) (f : A → k) (i : A) : k :=
  p.coeff.sum fun j c => c * f (i-j)

theorem strip_mul {w : A →+ ℝ} {B : ℝ} {p q : AddMonoidAlgebra k A}
    (hp : strip w B p) (hq : strip w B q) : strip w (B+B) (p*q) := by
  classical
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset p q hi)
  rw [map_add]
  exact ⟨add_nonneg (hp a ha).1 (hq b hb).1, add_le_add (hp a ha).2 (hq b hb).2⟩

theorem strip_sub {w : A →+ ℝ} {B : ℝ} {p q : AddMonoidAlgebra k A}
    (hp : strip w B p) (hq : strip w B q) : strip w B (p-q) := by
  classical
  intro i hi
  rw [AddMonoidAlgebra.coeff_sub] at hi
  exact (mem_union.mp (Finsupp.support_sub hi)).elim (hp i) (hq i)

theorem act_sub (p q : AddMonoidAlgebra k A) (f : A → k) (i : A) :
    act (p-q) f i = act p f i - act q f i := by
  unfold act
  rw [AddMonoidAlgebra.coeff_sub]
  exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)

theorem act_mul (p q : AddMonoidAlgebra k A) (f : A → k) (i : A) :
    act (p*q) f i = act p (act q f) i := by
  classical
  unfold act
  rw [AddMonoidAlgebra.mul_def]
  simp only [AddMonoidAlgebra.coeff_finsuppSum, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_sum_index (h := fun j c => c * f (i-j)) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (h := fun j c => c * f (i-j)) (zero_mul _), Finsupp.mul_sum, mul_assoc, sub_add_eq_sub_sub]

theorem act_precise {w : A →+ ℝ} {B h : ℝ} {p : AddMonoidAlgebra k A} {f : A → k}
    (hp : strip w B p) (hf : precise w h f) : precise w h (act p f) := by
  intro i hi
  simp only [act, Finsupp.sum]
  refine sum_eq_zero fun j hj => ?_
  have hlt : w (i-j) < h := by rw [map_sub]; linarith [(hp j hj).1]
  rw [hf _ hlt, mul_zero]

theorem act_finite {w : A →+ ℝ} {f : A → k} (hf : finiteBelow w f)
    (p : AddMonoidAlgebra k A) : finiteBelow w (act p f) := by
  intro h
  have hcover := p.coeff.support.finite_toSet.biUnion fun j _ =>
    (hf (h-w j)).image (fun a => a+j)
  refine hcover.subset ?_
  rintro i ⟨hi,hne⟩
  simp only [act, Finsupp.sum] at hne
  obtain ⟨j,hj,hterm⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine Set.mem_iUnion₂.mpr ⟨j,hj,i-j,⟨?_,?_⟩,sub_add_cancel _ _⟩
  · rw [map_sub]
    linarith
  · exact fun hz => hterm (by rw [hz,mul_zero])

/-- Multiply a nonzero series by a nonzero row entry. The lowest term
cannot cancel because the weight is injective. -/
theorem detect [NoZeroDivisors k] {w : A →+ ℝ} (hw : Function.Injective w)
    {B h : ℝ} {p : AddMonoidAlgebra k A} {f : A → k}
    (hp : strip w B p) (hn : p ≠ 0) (hf : finiteBelow w f)
    (fail : ¬precise w h f) : ¬precise w (h+B) (act p f) := by
  classical
  have hs : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun hz => hn (AddMonoidAlgebra.coeff_inj.mp
      (hz.trans AddMonoidAlgebra.coeff_zero.symm))
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ w hs
  unfold precise at fail
  simp only [not_forall] at fail
  let t := (hf h).toFinset
  have ht : t.Nonempty := by
    obtain ⟨i,hi,hne⟩ := fail
    exact ⟨i,((hf h).mem_toFinset).mpr ⟨hi,hne⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image t w ht
  have ha' : w a < h ∧ f a ≠ 0 := ((hf h).mem_toFinset).mp ha
  intro hp'
  have hz := hp' (a+j) (by rw [map_add]; linarith [ha'.1,(hp j hj).2])
  simp only [act, Finsupp.sum] at hz
  rw [sum_eq_single_of_mem j hj, add_sub_cancel_right] at hz
  · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hj) ha'.2) hz
  · intro b hb hbj
    have hw' : w j < w b := lt_of_le_of_ne (hmin b hb) (fun h => hbj (hw h.symm))
    have hlt : w (a+j-b) < w a := by rw [map_sub,map_add]; linarith
    have : f (a+j-b) = 0 := by
      by_contra hne
      exact (not_le.mpr hlt) (hm _ (((hf h).mem_toFinset).mpr ⟨hlt.trans ha'.1,hne⟩))
    rw [this,mul_zero]

variable [Fintype ι]

/-- Evaluation of a row on a finite family of series. -/
noncomputable def test (f : ι → A → k) (p : ι → AddMonoidAlgebra k A) (u : A) : k :=
  ∑ i, act (p i) (f i) u

theorem test_finite {w : A →+ ℝ} {f : ι → A → k} (hf : ∀ i, finiteBelow w (f i))
    (p : ι → AddMonoidAlgebra k A) : finiteBelow w (test f p) := by
  classical
  intro h
  have hcover := (univ : Finset ι).finite_toSet.biUnion fun i _ => act_finite (hf i) (p i) h
  refine hcover.subset ?_
  rintro u ⟨hu,hn⟩
  obtain ⟨i,hi,hv⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, act (p i) (f i) u) ≠ 0 from hn)
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hu,hv⟩

theorem test_zero (f : ι → A → k) : test f 0 = 0 := by
  funext u
  simp [test, act]

theorem test_minor (f : ι → A → k) (p q : ι → AddMonoidAlgebra k A) (i : ι) :
    test f (fun j => q i * p j - p i * q j) =
    act (q i) (test f p) - act (p i) (test f q) := by
  funext u
  simp only [test, act_sub, act_mul, Pi.sub_apply, Finset.sum_sub_distrib]
  change ∑ j, act (q i) (act (p j) (f j)) u - ∑ j, act (p i) (act (q j) (f j)) u =
    act (q i) (test f p) u - act (p i) (test f q) u
  congr 1 <;> simp only [test, act, Finsupp.sum, Finset.mul_sum] <;> rw [sum_comm]

def active (s : Finset ι) (p : ι → AddMonoidAlgebra k A) : Prop :=
  ∀ i, i ∉ s → p i = 0

omit [Fintype ι] in
theorem drop {s : Finset ι} [DecidableEq ι] {i : ι} {p : ι → AddMonoidAlgebra k A}
    (hp : active (insert i s) p) (h : p i = 0) : active s p := by
  intro j hjs
  by_cases hj : j = i
  · rw [hj,h]
  · exact hp j (by simp [hj,hjs])

theorem wider {w : A →+ ℝ} {B : ℝ} (hb : 0 ≤ B)
    {p : AddMonoidAlgebra k A} (hp : strip w B p) : strip w (B+B) p := by
  intro i hi
  exact ⟨(hp i hi).1, le_trans (hp i hi).2 (le_add_of_nonneg_right hb)⟩

/-- Elimination by cross multiplication of two rows. It is enough that
the supports of the rows have uniformly bounded widths, even though
the number and positions of their monomials may vary arbitrarily. -/
theorem exact_by_minors [NoZeroDivisors k] {w : A →+ ℝ} (hw : Function.Injective w)
    {f : ι → A → k} (hf : ∀ i, finiteBelow w (f i))
    (s : Finset ι) (B : ℝ) (hb : 0 ≤ B)
    (rows : ∀ h : ℝ, ∃ p, p ≠ 0 ∧ active s p ∧ (∀ j, strip w B (p j)) ∧
      precise w h (test f p)) :
    ∃ p, p ≠ 0 ∧ test f p = 0 := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨p,hp,ha,_⟩ := rows 0
    exact False.elim (hp (funext fun j => ha j (notMem_empty j)))
  | @insert i s _ ih =>
    by_contra fail
    apply fail
    apply ih (B+B) (add_nonneg hb hb)
    intro h
    obtain ⟨p,hp,ap,bp,pp⟩ := rows h
    by_cases pi : p i = 0
    · exact ⟨p,hp,drop ap pi,fun j => wider hb (bp j),pp⟩
    -- The first test is nonzero. Insist on enough additional precision in the
    -- second row that it cannot cancel a lowest term of the first.
    have np : test f p ≠ 0 := fun hz => fail ⟨p,hp,hz⟩
    obtain ⟨u,hu⟩ := Function.ne_iff.mp np
    let H := max h (w u + 1+B)
    obtain ⟨q,hq,aq,bq,pq⟩ := rows H
    have qh : precise w h (test f q) :=
      fun j hj => pq j (lt_of_lt_of_le hj (le_max_left _ _))
    by_cases qi : q i = 0
    · exact ⟨q,hq,drop aq qi,fun j => wider hb (bq j),qh⟩
    let r : ι → AddMonoidAlgebra k A := fun j => q i * p j - p i * q j
    have evalr : test f r = act (q i) (test f p) - act (p i) (test f q) :=
      test_minor f p q i
    have nr : r ≠ 0 := by
      intro hr
      have equal : act (q i) (test f p) = act (p i) (test f q) :=
        sub_eq_zero.mp (evalr.symm.trans (hr ▸ test_zero f))
      have bad : ¬precise w (w u + 1) (test f p) := fun h0 => hu (h0 u (by linarith))
      apply detect hw (bq i) qi (test_finite hf p) bad
      rw [equal]
      exact fun j hj => act_precise (bp i) pq j (lt_of_lt_of_le hj (le_max_right _ _))
    refine ⟨r,nr,?_,?_,?_⟩
    · intro j hjs
      by_cases hj : j = i
      · simp [r,hj,mul_comm]
      · have hh : j ∉ insert i s := by simp [hj,hjs]
        simp [r,ap j hh,aq j hh]
    · intro j
      exact strip_sub (strip_mul (bq i) (bp j)) (strip_mul (bp i) (bq j))
    · rw [evalr]
      intro j hj
      rw [Pi.sub_apply, act_precise (bq i) pp j hj, act_precise (bp i) qh j hj, sub_zero]

/-- Apply elimination to all columns at once. -/
theorem exact_relation [NoZeroDivisors k] {w : A →+ ℝ} (hw : Function.Injective w)
    {f : ι → A → k} (hf : ∀ i, finiteBelow w (f i))
    (B : ℝ) (hb : 0 ≤ B)
    (rows : ∀ h : ℝ, ∃ p, p ≠ 0 ∧ (∀ j, strip w B (p j)) ∧ precise w h (test f p)) :
    ∃ p, p ≠ 0 ∧ test f p = 0 := by
  apply exact_by_minors hw hf univ B hb
  intro h
  obtain ⟨p,hp,bp,pp⟩ := rows h
  exact ⟨p,hp,fun j hn => False.elim (hn (mem_univ j)),bp,pp⟩

/-- The third variable of the cube is absorbed into the coefficient
domain. On the other two exponents the weight is injective. -/
noncomputable def wt (α : ℝ) : ℤ × ℤ →+ ℝ where
  toFun u := (u.1 : ℝ) + α * u.2
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add]
    abel

theorem wt_injective {α : ℝ} (ha : Irrational α) : Function.Injective (wt α) := by
  intro u v huv
  change (u.1 : ℝ) + α * u.2 = (v.1 : ℝ) + α * v.2 at huv
  by_cases hs : u.2 = v.2
  · rw [hs] at huv
    exact Prod.ext (Int.cast_injective (add_right_cancel huv)) hs
  · have hne := sub_ne_zero.mpr hs
    exfalso
    apply (irrational_iff_ne_rational α).mp ha (v.1-u.1) (u.2-v.2) hne
    rw [eq_div_iff (Int.cast_ne_zero.mpr hne),Int.cast_sub,Int.cast_sub]
    linarith

theorem quadrant {α : ℝ} (hα : 0 < α) (f : ℤ × ℤ → k)
    (hs : ∀ u, f u ≠ 0 → 0 ≤ u.1 ∧ 0 ≤ u.2) : finiteBelow (wt α) f := by
  intro h
  obtain ⟨m,hm⟩ := exists_nat_gt h
  obtain ⟨n,hn⟩ := exists_nat_gt (h / α)
  refine ((Set.finite_Icc (0:ℤ) (m:ℤ)).prod (Set.finite_Icc (0:ℤ) (n:ℤ))).subset ?_
  rintro u ⟨hw,hf⟩
  obtain ⟨hu,hv⟩ := hs u hf
  change (u.1:ℝ) + α*u.2 < h at hw
  have left : (0:ℝ) ≤ u.1 := by exact_mod_cast hu
  have right : (0:ℝ) ≤ u.2 := by exact_mod_cast hv
  have h1 : (u.1:ℝ) ≤ m := by linarith [mul_nonneg hα.le right]
  have h2 : (u.2:ℝ) ≤ n := by
    apply le_trans _ hn.le
    apply (le_div_iff₀ hα).mpr
    linarith
  exact ⟨⟨hu, by exact_mod_cast h1⟩,⟨hv, by exact_mod_cast h2⟩⟩

/-- Given independence over Laurent polynomials, one cutoff works for
all nonzero rows in the strip. The actual finite monomial sets can vary. -/
theorem finite_precision [NoZeroDivisors k] {α : ℝ} (ha : Irrational α) (hα : 0 < α)
    (f : ι → ℤ × ℤ → k) (hs : ∀ i u, f i u ≠ 0 → 0 ≤ u.1 ∧ 0 ≤ u.2)
    (indep : ∀ p, test f p = 0 → p = 0)
    (B : ℝ) (hb : 0 ≤ B) :
    ∃ n : ℕ, ∀ p, p ≠ 0 → (∀ i, strip (wt α) B (p i)) →
      ∃ u, wt α u < n ∧ test f p u ≠ 0 := by
  classical
  by_contra! fail
  have rows : ∀ h : ℝ, ∃ p, p ≠ 0 ∧ (∀ i, strip (wt α) B (p i)) ∧
      precise (wt α) h (test f p) := by
    intro h
    obtain ⟨n,hn⟩ := exists_nat_gt h
    obtain ⟨p,hp,bp,e⟩ := fail n
    exact ⟨p,hp,bp,fun u hu => e u (hu.trans hn)⟩
  obtain ⟨p,hp,hzero⟩ := exact_relation (wt_injective ha)
    (fun i => quadrant hα (f i) (hs i)) B hb rows
  exact hp (indep p hzero)

#print axioms wt_injective
#print axioms quadrant
#print axioms finite_precision
#print axioms strip_mul
#print axioms strip_sub
#print axioms act_sub
#print axioms act_mul
#print axioms act_precise
#print axioms act_finite
#print axioms detect
#print axioms test_finite
#print axioms test_zero
#print axioms test_minor
#print axioms drop
#print axioms wider
#print axioms exact_by_minors
#print axioms exact_relation
end Cramer
