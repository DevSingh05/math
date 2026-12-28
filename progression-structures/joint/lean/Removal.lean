import Centres

/-! Apply the two-centre lemma to induced subgraphs and select charges.
The colour assigned at removal is the missing colour at that vertex.
No pair joined in that colour can receive the same charge. -/
namespace TwoCentres

open Finset
variable {V X : Type*}

def restrict (G : Link V X) (s : Finset V) : Link (↥s) X :=
  fun i a b F c => G i a.val b.val F c

variable {G : Link V X} {s : Finset V} {i r j : ℕ} {u v : ↥s}
  {F : X ≃ X} {x : X}

theorem Walk.full (p : Walk (restrict G s) i u v F r) : Walk G i u.val v.val F r := by
  induction p with
  | nil => exact .nil _
  | cons edge level _ ih => exact .cons edge level ih

theorem Seen.full (h : Seen (restrict G s) i r u j x) : Seen G i r u.val j x := by
  obtain ⟨v,w,P,B,n,c,hp,hn,he,hc⟩ := h
  exact ⟨v.val,w.val,P,B,n,c,hp.full,hn,he,hc⟩

theorem Conditions.restrictTo (h : Conditions G i r) (s : Finset V) :
    Conditions (restrict G s) i r := by
  constructor
  · intro u v F c e x hx
    apply h.align (u := u.val) (v := v.val) (F := F) e
    exact Or.imp Seen.full Seen.full hx
  · intro u v F c e l j x y hl hj a b he
    exact h.separate (u := u.val) (v := v.val) (F := F) e hl hj a.full b.full he

/-- Uniform over all induced subgraphs. -/
theorem missing_on (G : Link V X) (H : ℕ) (R : ℕ → ℕ)
    (size : ∀ i < H, 2*R (i+1)+1 ≤ R i)
    (hyp : ∀ i < H, Conditions G i (R (i+1)))
    (bounded : ∀ ⦃l u v F c⦄, G l u v F c → l < H)
    (centres : Bool → X) (distinct : centres false ≠ centres true)
    (s : Finset V) (hs : s.Nonempty) :
    ∃ u ∈ s, ∃ b : Bool, ∀ v ∈ s, ∀ l F, ¬ G l u v F (centres b) := by
  have : Nonempty (↥s) := by obtain ⟨a,ha⟩ := hs; exact ⟨⟨a,ha⟩⟩
  obtain ⟨u,hu⟩ := missing (restrict G s) H R size
    (fun i h => (hyp i h).restrictTo s) (fun _ _ _ _ _ e => bounded e)
  refine ⟨u.val,u.property,?_⟩
  by_cases ha : ∃ v : ↥s, ∃ l F, G l u.val v.val F (centres false)
  · obtain ⟨v,l,F,he⟩ := ha
    refine ⟨true,?_⟩
    intro w hw j P he'
    exact distinct (hu (v := v) (w := ⟨w,hw⟩) (l := l) (j := j) (F := F)
      (P := P) he he')
  · exact ⟨false,fun v hv l F e => ha ⟨⟨v,hv⟩,l,F,e⟩⟩

theorem strip (G : Link V X) (centres : Bool → X)
    (symm : ∀ ⦃l u v F c⦄, G l u v F c → G l v u F.symm c)
    (miss : ∀ t : Finset V, t.Nonempty →
        ∃ u ∈ t, ∃ b : Bool, ∀ v ∈ t, ∀ l F, ¬ G l u v F (centres b))
    (s : Finset V) :
    ∃ f : V → Bool, ∀ u ∈ s, ∀ v ∈ s, f u = f v → ∀ l F, ¬ G l u v F (centres (f u)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨u,hu,b,hb⟩ := miss S hn
      obtain ⟨f,hf⟩ := ih (S.erase u) (erase_ssubset hu)
      refine ⟨fun w => if w=u then b else f w, ?_⟩
      intro v hv w hw h l F he
      by_cases hvu : v=u
      · subst v
        apply hb w hw l F
        simpa using he
      · by_cases hwu : w=u
        · subst w
          rw [h] at he
          apply hb v hv l F.symm
          simpa using symm he
        · simp only [if_neg hvu,if_neg hwu] at h
          simp only [if_neg hvu] at he
          exact hf v (mem_erase.mpr ⟨hvu,hv⟩) w (mem_erase.mpr ⟨hwu,hw⟩) h l F he
    · exact ⟨fun _ => false, fun v hv => (hn ⟨v,hv⟩).elim⟩

/-- Charging the missing side at every vertex. -/
theorem removal (G : Link V X) (H : ℕ) (R : ℕ → ℕ)
    (size : ∀ i < H, 2*R (i+1)+1 ≤ R i)
    (hyp : ∀ i < H, Conditions G i (R (i+1)))
    (bounded : ∀ ⦃l u v F c⦄, G l u v F c → l < H)
    (symm : ∀ ⦃l u v F c⦄, G l u v F c → G l v u F.symm c)
    (centres : Bool → X) (distinct : centres false ≠ centres true)
    (s : Finset V) :
    ∃ f : V → Bool, ∀ u ∈ s, ∀ v ∈ s, f u = f v → ∀ l F, ¬ G l u v F (centres (f u)) :=
  strip G centres symm (missing_on G H R size hyp bounded centres distinct) s

end TwoCentres

#print axioms TwoCentres.missing_on
#print axioms TwoCentres.strip
#print axioms TwoCentres.removal
