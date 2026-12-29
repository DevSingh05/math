import PackFit
import PackScreen
import RationalCover

/-! Blocks are split into adjacent integer intervals. A leaf may discharge
every tuple at once, or run the pointwise checker on just that block. -/
namespace Five.Box7.Pack
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def cube (n : ℕ) : Box := ⟨fun _ => -(n:ℤ),fun _ => n⟩
def nodes (B : Box) : Finset Node :=
  Fintype.piFinset (fun i => Finset.Icc (B.lo i) (B.hi i))
lemma mem (q : Node) (B : Box) : q ∈ nodes B ↔ InBox q B := by
  simp only [nodes,Fintype.mem_piFinset,Finset.mem_Icc,InBox]
def left (B : Box) (i : Fin 8) (k : ℤ) : Box :=
  ⟨B.lo,Function.update B.hi i k⟩
def right (B : Box) (i : Fin 8) (k : ℤ) : Box :=
  ⟨Function.update B.lo i (k+1),B.hi⟩

lemma split {B : Box} {q : Node} (h : InBox q B) (i : Fin 8) (k : ℤ) :
    InBox q (left B i k) ∨ InBox q (right B i k) := by
  rcases le_or_gt (q i) k with p|p
  · left;intro j
    refine ⟨(h j).1,?_⟩
    by_cases e : j=i
    · subst j;simpa [left]
    simpa [left,e] using (h j).2
  · right;intro j
    refine ⟨?_,(h j).2⟩
    by_cases e : j=i
    · subst j;simp only [right,Function.update_self];omega
    simpa [right,e] using (h j).1

inductive Tree
  | reject
  | localFit (σ : Equiv.Perm Vertex)
  | view (index : ℕ)
  | scan
  | branch (axis : Fin 8) (cut : ℤ) (l r : Tree)

def walk (n : ℕ) (r : ℚ) (L : List RCard) : Tree → Box → Bool
  | .reject, B => decide (skip n B)
  | .localFit σ, B => decide (near n B σ)
  | .view i, B => match L[i]? with
    | some c => decide (fit n B r c)
    | none => false
  | .scan, B => decide (∀ q ∈ nodes B, covers n r L q)
  | .branch i k l h, B =>
    decide (B.lo i ≤ k ∧ k < B.hi i) && walk n r L l (left B i k) && walk n r L h (right B i k)

theorem walk_sound {n : ℕ} {r : ℚ} {L : List RCard} {T : Tree} {B : Box}
    (ok : walk n r L T B = true) {q : Node} (h : InBox q B) : covers n r L q := by
  induction T generalizing B with
  | reject =>
    rw [walk,decide_eq_true_eq] at ok
    exact fun b => (skip_sound h ok b).elim
  | localFit σ =>
    rw [walk,decide_eq_true_eq] at ok
    exact fun _ => Or.inl (near_sound h ok)
  | view i =>
    rw [walk] at ok
    split at ok
    · rename_i c eq
      exact fun _ => Or.inr ⟨c,List.mem_of_getElem? eq,fit_sound h (of_decide_eq_true ok)⟩
    · contradiction
  | scan =>
    rw [walk,decide_eq_true_eq] at ok
    exact ok q ((mem _ _).mpr h)
  | branch i k l v il iv =>
    rw [walk,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases split h i k with p|p
    · exact il ok.1.2 p
    · exact iv ok.2 p

def audit (n : ℕ) (c : Certificate) (T : Tree) : Bool :=
  guard n c && walk n c.r c.cards T (cube n)

theorem audit_sound {n : ℕ} {c : Certificate} {T : Tree}
    (h : audit n c T = true) : verify n c = true := by
  rw [audit,Bool.and_eq_true] at h
  rw [verify,Bool.and_eq_true]
  refine ⟨h.1,accept_iff.mpr fun q b => walk_sound h.2 ?_⟩
  exact fun i => abs_le.mp (b i)

theorem audit_iff : Sharp ↔ ∃ n c T, audit n c T = true := by
  rw [single_iff]
  constructor
  · rintro ⟨n,c,e⟩
    refine ⟨n,c,.scan,?_⟩
    rwa [audit,walk,show nodes (cube n) = inputs n from rfl]
  · rintro ⟨n,c,T,h⟩
    exact ⟨n,c,audit_sound h⟩
#print axioms walk_sound
#print axioms audit_iff
end Five.Box7.Pack
