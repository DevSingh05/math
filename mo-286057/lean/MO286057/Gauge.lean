/-
Counting solutions of a system of "transport" constraints  `f(w_e) (t i) = t i'`
(a labelled-graph homomorphism count), for a group `W` acting on `V` through `f : W →* Perm V`.

`gauge_exists`: every constraint system with labels of length ≤ 1 can be solved "by spanning
forest": there are roots `p`, transports `u` and loop conditions `C` (each a conjugate of an
element of length ≤ number of variables) describing the solution set *uniformly in `f`*.
`card_sol_eq`: hence two actions that have the same fixed points for all conjugates of short
elements have the same number of solutions.
-/
import Mathlib

namespace MO286057
open scoped Classical
open Finset Equiv

theorem pinv_apply {α : Type*} (f : Perm α) (x : α) : f⁻¹ (f x) = x := Perm.inv_eq_iff_eq.mpr rfl
theorem papply_inv {α : Type*} (f : Perm α) (x : α) : f (f⁻¹ x) = x := Perm.eq_inv_iff_eq.mp rfl

variable {W ι V : Type*} [Group W] [Fintype ι]

/-- `t` solves the constraint system `S` under the action `f`. -/
def IsSol (f : W →* Perm V) (S : Finset (ι × ι × W)) (t : ι → V) : Prop :=
  ∀ e ∈ S, f e.2.2 (t e.1) = t e.2.1

omit [Fintype ι] in
theorem isSol_insert (f : W →* Perm V) (S : Finset (ι × ι × W)) (e : ι × ι × W) (t : ι → V) :
    IsSol f (insert e S) t ↔ f e.2.2 (t e.1) = t e.2.1 ∧ IsSol f S t := by
  unfold IsSol; rw [Finset.forall_mem_insert]

theorem gauge_exists (ℓ : W → ℕ) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x, ℓ x⁻¹ = ℓ x) (h1 : ℓ 1 = 0)
    (S : Finset (ι × ι × W)) (hS : ∀ e ∈ S, ℓ e.2.2 ≤ 1) :
    ∃ (p : ι → ι) (u : ι → W) (C : Finset (ι × W)),
      (∀ i, p (p i) = p i) ∧ (∀ i, u (p i) = 1) ∧
      (∀ i i', p i = p i' →
        ℓ (u i' * (u i)⁻¹) + 1 ≤ (univ.filter (fun x => p x = p i)).card) ∧
      (∀ c ∈ C, p c.1 = c.1 ∧ ∃ x y, c.2 = y * x * y⁻¹ ∧ ℓ x ≤ Fintype.card ι) ∧
      ∀ (f : W →* Perm V) (t : ι → V), IsSol f S t ↔
        ((∀ i, t i = f (u i) (t (p i))) ∧ ∀ c ∈ C, f c.2 (t c.1) = t c.1) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id, fun _ => 1, ∅, fun _ => rfl, fun _ => rfl, ?_, by simp, ?_⟩
    · intro i i' _
      simp [h1]
      exact ⟨i, by simp⟩
    · intro f t; simp [IsSol]
  | insert e₀ S _ ih =>
    obtain ⟨p, u, C, hp, hu, hb, hC, hd⟩ := ih (fun e he => hS e (Finset.mem_insert_of_mem he))
    obtain ⟨a, a', g⟩ := e₀
    have hg : ℓ g ≤ 1 := hS (a, a', g) (Finset.mem_insert_self _ _)
    by_cases hj : p a = p a'
    · -- the new constraint closes a loop inside one component
      refine ⟨p, u, insert (p a, (u a')⁻¹ * g * u a) C, hp, hu, hb, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · refine ⟨hp a, (u a) * (u a')⁻¹ * g, (u a)⁻¹, by group, ?_⟩
          have b1 := hb a' a hj.symm
          have b2 := hmul (u a * (u a')⁻¹) g
          have b3 : (univ.filter (fun x => p x = p a')).card ≤ Fintype.card ι :=
            Finset.card_le_univ _
          omega
        · exact hC c hc
      · intro f t
        rw [isSol_insert, hd f t]
        constructor
        · rintro ⟨h0, hi, hc⟩
          refine ⟨hi, ?_⟩
          intro c hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc'
          · have e1 : f g (f (u a) (t (p a))) = f (u a') (t (p a)) := by
              rw [← hi a]; rw [hj, ← hi a']; exact h0
            simp only [map_mul, map_inv, Perm.mul_apply]
            rw [e1, pinv_apply]
          · exact hc c hc'
        · rintro ⟨hi, hc⟩
          refine ⟨?_, hi, fun c hc' => hc c (Finset.mem_insert_of_mem hc')⟩
          have e1 := hc _ (Finset.mem_insert_self _ _)
          simp only [map_mul, map_inv, Perm.mul_apply] at e1
          rw [Perm.inv_eq_iff_eq] at e1
          show f g (t a) = t a'
          rw [hi a, hi a', ← hj]; exact e1
    · -- the new constraint merges two components: re-root the component of `a'` at `p a`
      obtain ⟨j, hjdef⟩ : ∃ j, j = p a := ⟨_, rfl⟩
      obtain ⟨j', hj'def⟩ : ∃ j', j' = p a' := ⟨_, rfl⟩
      obtain ⟨h, hhdef⟩ : ∃ h, h = (u a')⁻¹ * g * u a := ⟨_, rfl⟩
      have hjj' : j ≠ j' := by rw [hjdef, hj'def]; exact hj
      have hpj : p j = j := by rw [hjdef, hp]
      have hpj' : p j' = j' := by rw [hj'def, hp]
      have huj : u j = 1 := by rw [hjdef, hu]
      have huj' : u j' = 1 := by rw [hj'def, hu]
      have hpa : p a = j := hjdef.symm
      have hpa' : p a' = j' := hj'def.symm
      let p' : ι → ι := fun x => if p x = j' then j else p x
      let u' : ι → W := fun x => if p x = j' then u x * h else u x
      have p'1 : ∀ x, p x = j' → p' x = j := fun x hx => if_pos hx
      have p'2 : ∀ x, p x ≠ j' → p' x = p x := fun x hx => if_neg hx
      have u'1 : ∀ x, p x = j' → u' x = u x * h := fun x hx => if_pos hx
      have u'2 : ∀ x, p x ≠ j' → u' x = u x := fun x hx => if_neg hx
      have hpjj' : p j ≠ j' := by rw [hpj]; exact hjj'
      -- cardinalities of components
      have F1 : ∀ i, p i ≠ j' → (univ.filter (fun x => p x = p i)).card
          ≤ (univ.filter (fun x => p' x = p' i)).card := by
        intro i hi
        apply Finset.card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [p'2 i hi, p'2 x (by rw [hx]; exact hi), hx]
      have F2 : (univ.filter (fun x => p x = j)).card + (univ.filter (fun x => p x = j')).card
          ≤ (univ.filter (fun x => p' x = j)).card := by
        rw [← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card
          intro x hx
          simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
          rcases hx with hx | hx
          · rw [p'2 x (by rw [hx]; exact hjj'), hx]
          · exact p'1 x hx
        · rw [Finset.disjoint_filter]
          intro x _ hx hx'
          exact hjj' (hx.symm.trans hx')
      refine ⟨p', u', C.image (fun c => if c.1 = j' then (j, h⁻¹ * c.2 * h) else c),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : p i = j'
        · rw [p'1 i hi, p'2 j hpjj', hpj]
        · rw [p'2 i hi, p'2 (p i) (by rw [hp]; exact hi), hp]
      · intro i
        by_cases hi : p i = j'
        · rw [p'1 i hi, u'2 j hpjj', huj]
        · rw [p'2 i hi, u'2 (p i) (by rw [hp]; exact hi), hu]
      · intro i i' hii'
        by_cases hi : p i = j' <;> by_cases hi' : p i' = j'
        · have e : u' i' * (u' i)⁻¹ = u i' * (u i)⁻¹ := by
            rw [u'1 i hi, u'1 i' hi']; group
          have b1 := hb i i' (hi.trans hi'.symm)
          rw [hi] at b1
          rw [e, p'1 i hi]
          omega
        · have hpi' : p i' = j := by
            have := hii'; rw [p'1 i hi, p'2 i' hi'] at this; exact this.symm
          have e : u' i' * (u' i)⁻¹ = (u i' * (u a)⁻¹) * g⁻¹ * (u a' * (u i)⁻¹) := by
            rw [u'1 i hi, u'2 i' hi', hhdef]; group
          have b1 := hb a i' (hpa.trans hpi'.symm)
          have b2 := hb i a' (hi.trans hpa'.symm)
          rw [hpa] at b1
          rw [hi] at b2
          have b3 := hmul ((u i' * (u a)⁻¹) * g⁻¹) (u a' * (u i)⁻¹)
          have b4 := hmul (u i' * (u a)⁻¹) g⁻¹
          rw [hinv g] at b4
          rw [e, p'1 i hi]
          omega
        · have hpi : p i = j := by
            have := hii'; rw [p'2 i hi, p'1 i' hi'] at this; exact this
          have e : u' i' * (u' i)⁻¹ = (u i' * (u a')⁻¹) * g * (u a * (u i)⁻¹) := by
            rw [u'2 i hi, u'1 i' hi', hhdef]; group
          have b1 := hb a' i' (hpa'.trans hi'.symm)
          have b2 := hb i a (hpi.trans hpa.symm)
          rw [hpa'] at b1
          rw [hpi] at b2
          have b3 := hmul ((u i' * (u a')⁻¹) * g) (u a * (u i)⁻¹)
          have b4 := hmul (u i' * (u a')⁻¹) g
          rw [e, p'2 i hi, hpi]
          omega
        · have hpp : p i = p i' := by
            have := hii'; rw [p'2 i hi, p'2 i' hi'] at this; exact this
          have b1 := hb i i' hpp
          have b2 := F1 i hi
          rw [u'2 i hi, u'2 i' hi']
          omega
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hc1, x, y, hxy, hx⟩ := hC c₀ hc₀
        by_cases hcj : c₀.1 = j'
        · rw [if_pos hcj]
          refine ⟨by rw [p'2 j hpjj', hpj], x, h⁻¹ * y, ?_, hx⟩
          show h⁻¹ * c₀.2 * h = _
          rw [hxy]; group
        · rw [if_neg hcj]
          exact ⟨by rw [p'2 _ (by rw [hc1]; exact hcj), hc1], x, y, hxy, hx⟩
      · intro f t
        rw [isSol_insert, hd f t]
        show (f g (t a) = t a' ∧ _) ↔ _
        have fh : ∀ v, f h v = (f (u a'))⁻¹ (f g (f (u a) v)) := by
          intro v; rw [hhdef]; simp only [map_mul, map_inv, Perm.mul_apply]
        constructor
        · rintro ⟨h0, hi, hc⟩
          have key : t j' = f h (t j) := by
            rw [fh, eq_comm, Perm.inv_eq_iff_eq]
            have e1 := hi a
            have e2 := hi a'
            rw [hpa] at e1
            rw [hpa'] at e2
            rw [← e1, ← e2]; exact h0
          refine ⟨?_, ?_⟩
          · intro i
            by_cases hpi : p i = j'
            · rw [u'1 i hpi, p'1 i hpi, map_mul, Perm.mul_apply, ← key]
              have := hi i; rw [hpi] at this; exact this
            · rw [u'2 i hpi, p'2 i hpi]; exact hi i
          · intro c hc'
            obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc'
            have e0 := hc c₀ hc₀
            by_cases hcj : c₀.1 = j'
            · rw [if_pos hcj]
              show f (h⁻¹ * c₀.2 * h) (t j) = t j
              rw [hcj] at e0
              simp only [map_mul, map_inv, Perm.mul_apply]
              rw [← key, e0, key, pinv_apply]
            · rw [if_neg hcj]; exact e0
        · rintro ⟨hi, hc⟩
          have key : t j' = f h (t j) := by
            have := hi j'
            rw [u'1 j' hpj', p'1 j' hpj', huj', one_mul] at this
            exact this
          have hi0 : ∀ i, t i = f (u i) (t (p i)) := by
            intro i
            by_cases hpi : p i = j'
            · have := hi i
              rw [u'1 i hpi, p'1 i hpi, map_mul, Perm.mul_apply, ← key] at this
              rw [hpi]; exact this
            · have := hi i
              rw [u'2 i hpi, p'2 i hpi] at this
              exact this
          refine ⟨?_, hi0, ?_⟩
          · have e1 := hi0 a
            have e2 := hi0 a'
            rw [hpa] at e1
            rw [hpa'] at e2
            rw [e1, e2, key, fh, papply_inv]
          · intro c hc₀
            have e0 := hc _ (Finset.mem_image_of_mem _ hc₀)
            by_cases hcj : c.1 = j'
            · rw [if_pos hcj] at e0
              have e0' : f (h⁻¹ * c.2 * h) (t j) = t j := e0
              simp only [map_mul, map_inv, Perm.mul_apply] at e0'
              rw [Perm.inv_eq_iff_eq, ← key] at e0'
              rw [hcj]; exact e0'
            · rw [if_neg hcj] at e0; exact e0

variable [Fintype V]

theorem card_sol_le (ℓ : W → ℕ) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x, ℓ x⁻¹ = ℓ x) (h1 : ℓ 1 = 0) (f₁ f₂ : W →* Perm V)
    (hloc : ∀ x y v, ℓ x ≤ Fintype.card ι → f₁ (y * x * y⁻¹) v = v → f₂ (y * x * y⁻¹) v = v)
    (S : Finset (ι × ι × W)) (hS : ∀ e ∈ S, ℓ e.2.2 ≤ 1) :
    (univ.filter (fun t : ι → V => IsSol f₁ S t)).card
      ≤ (univ.filter (fun t : ι → V => IsSol f₂ S t)).card := by
  obtain ⟨p, u, C, hp, hu, -, hC, hd⟩ := gauge_exists (V := V) ℓ hmul hinv h1 S hS
  refine Finset.card_le_card_of_injOn (fun t i => f₂ (u i) (t (p i))) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨hi, hc⟩ := (hd f₁ t).mp ht
    rw [hd f₂]
    refine ⟨?_, ?_⟩
    · intro i
      show f₂ (u i) (t (p i)) = f₂ (u i) (f₂ (u (p i)) (t (p (p i))))
      rw [hu, hp, map_one, Perm.one_apply]
    · intro c hcC
      obtain ⟨hc1, x, y, hxy, hx⟩ := hC c hcC
      show f₂ c.2 (f₂ (u c.1) (t (p c.1))) = f₂ (u c.1) (t (p c.1))
      have huc : u c.1 = 1 := by rw [← hc1, hu]
      rw [huc, hc1, map_one, Perm.one_apply, hxy]
      apply hloc x y _ hx
      rw [← hxy]; exact hc c hcC
  · intro t ht t' ht' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    obtain ⟨hi, -⟩ := (hd f₁ t).mp ht
    obtain ⟨hi', -⟩ := (hd f₁ t').mp ht'
    funext i
    have e := congrFun heq (p i)
    simp only [hu, hp, map_one, Perm.one_apply] at e
    rw [hi i, hi' i, e]

/-- **Locality of homomorphism counts.**  If two actions `f₁, f₂` of `W` on `V` have the same
fixed points for every conjugate of an element of length at most the number of variables, then
every constraint system with labels of length ≤ 1 has the same number of solutions. -/
theorem card_sol_eq (ℓ : W → ℕ) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x, ℓ x⁻¹ = ℓ x) (h1 : ℓ 1 = 0) (f₁ f₂ : W →* Perm V)
    (hloc : ∀ x y v, ℓ x ≤ Fintype.card ι → (f₁ (y * x * y⁻¹) v = v ↔ f₂ (y * x * y⁻¹) v = v))
    (S : Finset (ι × ι × W)) (hS : ∀ e ∈ S, ℓ e.2.2 ≤ 1) :
    (univ.filter (fun t : ι → V => IsSol f₁ S t)).card
      = (univ.filter (fun t : ι → V => IsSol f₂ S t)).card :=
  le_antisymm
    (card_sol_le ℓ hmul hinv h1 f₁ f₂ (fun x y v hx => (hloc x y v hx).mp) S hS)
    (card_sol_le ℓ hmul hinv h1 f₂ f₁ (fun x y v hx => (hloc x y v hx).mpr) S hS)

end MO286057
