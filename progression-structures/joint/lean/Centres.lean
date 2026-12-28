import Mathlib.Tactic

/-! The two-centre graph lemma. All maps take points backwards along walks.
The bound on the radius is an input, so any larger valid radii are allowed. -/

namespace TwoCentres

variable {V X : Type*}
abbrev Link (V X : Type*) := ℕ → V → V → (X ≃ X) → X → Prop

/-- A walk from u to v using only levels at least h, and its pullback map. -/
inductive Walk (G : Link V X) (h : ℕ) : V → V → (X ≃ X) → ℕ → Prop where
  | nil (v) : Walk G h v v (Equiv.refl X) 0
  | cons {u v w F P c l n} (e : G l u v F c) (ge : h ≤ l)
      (p : Walk G h v w P n) : Walk G h u w (P.trans F) (n+1)

variable {G : Link V X} {h r : ℕ} {u v w : V} {F P Q : X ≃ X} {m n : ℕ}

theorem Walk.lower (p : Walk G (h+1) u v P n) : Walk G h u v P n := by
  induction p with
  | nil => exact .nil _
  | cons e ge _ ih => exact .cons e (by omega) ih

theorem Walk.join (p : Walk G h u v P n) (q : Walk G h v w Q m) :
    Walk G h u w (Q.trans P) (n+m) := by
  induction p with
  | nil => simpa using q
  | @cons x y v F A c l k e ge _ ih =>
    have z := Walk.cons e ge (ih q)
    rw [show k + 1 + m = k + m + 1 by omega]
    exact z

/-- A mark of level l visible after a short walk in the remaining graph. -/
def Seen (G : Link V X) (h r : ℕ) (u : V) (l : ℕ) (x : X) : Prop :=
  ∃ v w P B n c, Walk G h u v P n ∧ n ≤ r ∧ G l v w B c ∧ P c = x

def Good (G : Link V X) (h r : ℕ) (u : V) : Prop :=
  ∀ ⦃l j : ℕ⦄ ⦃x y : X⦄, l < h → j < h → Seen G h r u l x → Seen G h r u j y → x = y

/-- Alignment in both orientations and separation of two older centres. -/
structure Conditions (G : Link V X) (h r : ℕ) : Prop where
  align : ∀ ⦃u v F c⦄, G h u v F c → ∀ ⦃x⦄,
    (Seen G (h+1) r u h x ∨ Seen G (h+1) r v h x) → x = c
  separate : ∀ ⦃u v F c⦄, G h u v F c →
    ∀ ⦃l j x y⦄, l < h → j < h →
    Seen G (h+1) r u l x → Seen G (h+1) r v j y → x = F y → x = c

theorem Seen.before {z : V} {A : X ≃ X} {k R l : ℕ} {x : X}
    (a : Seen G (h+1) r u l x) (s : Walk G h z u A k) (len : k+r ≤ R) :
    Seen G h R z l (A x) := by
  obtain ⟨v,w,P,B,n,c,p,hn,e,rfl⟩ := a
  exact ⟨v,w,_,B,_,c,s.join p.lower,by omega,e,rfl⟩

theorem advance {R : ℕ} {z : V} (size : 2*r+1 ≤ R)
    (cond : Conditions G h r) (ok : Good G h R z) : ∃ u, Good G (h+1) r u := by
  by_cases edge : ∃ x, Seen G (h+1) r z h x
  · obtain ⟨_,u,v,S,F,k,c,s,hk,e,rfl⟩ := edge
    by_cases bad : ∃ l x, l < h ∧ Seen G (h+1) r u l x ∧ x ≠ c
    · obtain ⟨l,x,hl,hx,hne⟩ := bad
      have all_v : ∀ j y, j < h+1 → Seen G (h+1) r v j y → y = c := by
        intro j y hj hy
        by_cases eq : j = h
        · subst j; exact cond.align e (.inr hy)
        have sj := s.lower.join (Walk.cons e le_rfl (Walk.nil v))
        have eqn := ok hl (show j < h by omega)
          (hx.before s.lower (by omega)) (hy.before sj (by omega))
        have hf : x = F y := S.injective eqn
        exact (hne (cond.separate e hl (by omega) hx hy hf)).elim
      exact ⟨v, fun _ _ _ _ h1 h2 a b =>
        (all_v _ _ h1 a).trans (all_v _ _ h2 b).symm⟩
    · have all_u : ∀ l x, l < h+1 → Seen G (h+1) r u l x → x = c := by
        intro l x hl hx
        by_cases eq : l = h
        · subst l; exact cond.align e (.inl hx)
        exact by_contra fun hne => bad ⟨l,x,by omega,hx,hne⟩
      exact ⟨u, fun _ _ _ _ h1 h2 a b =>
        (all_u _ _ h1 a).trans (all_u _ _ h2 b).symm⟩
  · refine ⟨z, ?_⟩
    intro l j x y hl hj hx hy
    have nl : l ≠ h := by rintro rfl; exact edge ⟨_,hx⟩
    have nj : j ≠ h := by rintro rfl; exact edge ⟨_,hy⟩
    exact ok (show l < h by omega) (show j < h by omega)
      (hx.before (Walk.nil z) (by omega)) (hy.before (Walk.nil z) (by omega))

theorem missing [Nonempty V] (G : Link V X) (H : ℕ) (R : ℕ → ℕ)
    (size : ∀ i < H, 2*R (i+1)+1 ≤ R i)
    (hyp : ∀ i < H, Conditions G i (R (i+1)))
    (bounded : ∀ ⦃l u v F c⦄, G l u v F c → l < H) :
    ∃ u, ∀ ⦃l j v w F P c d⦄, G l u v F c → G j u w P d → c = d := by
  have step (i : ℕ) (hi : i ≤ H) : ∃ u, Good G i (R i) u := by
    induction i with
    | zero =>
      obtain ⟨u⟩ := ‹Nonempty V›
      exact ⟨u, fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ i ih =>
      obtain ⟨u,ok⟩ := ih (by omega)
      exact advance (size i hi) (hyp i hi) ok
  obtain ⟨u,ok⟩ := step H le_rfl
  refine ⟨u, ?_⟩
  intro l j v w F P c d e f
  exact ok (bounded e) (bounded f)
    ⟨u,v,_,_,0,_,Walk.nil u,Nat.zero_le _,e,rfl⟩
    ⟨u,w,_,_,0,_,Walk.nil u,Nat.zero_le _,f,rfl⟩

end TwoCentres

#print axioms TwoCentres.advance
#print axioms TwoCentres.missing
