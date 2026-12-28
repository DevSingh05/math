import RatScreen
import RatCheck
import FrameFit
import LocalBox
import LevelConverse
import LevelForward

/-! A rational certificate library for an entire finite level. Every
comparison in the node checker uses rational or integer arithmetic. -/
namespace Five.Box7
open Tetra FourVertex Meter Cells Passage5
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

def covers (n : ℕ) (r : ℚ) (cards : List RCard) (q : Fin 8 → ℤ) : Prop :=
  screenQ n q → localQ n q ∨ ∃ v ∈ cards, check v n q r

instance (n : ℕ) (r : ℚ) (cards : List RCard) (q : Fin 8 → ℤ) :
    Decidable (covers n r cards q) := by unfold covers;infer_instance

def accept (n : ℕ) (r : ℚ) (cards : List RCard) : Bool :=
  decide (∀ q ∈ inputs n, covers n r cards q)

theorem accept_iff {n : ℕ} {r : ℚ} {cards : List RCard} :
    accept n r cards = true ↔ ∀ q, (∀ i, |q i| ≤ (n:ℤ)) → covers n r cards q := by
  simp only [accept,mem_inputs,decide_eq_true_eq]

lemma represent {a : Space} (h : ratVec a) : ∃ p, embed p = a := by
  choose p hp using h
  refine ⟨p,?_⟩
  ext i;fin_cases i <;> exact (hp _).symm

theorem of_pass {n : ℕ} {q : Fin 8 → ℤ} {r : ℚ}
    (h : passes (hull (geom (grid n q))) (r:ℝ)) :
    ∃ v, check v n q r := by
  obtain ⟨a,b,c,d,x,y,A,B,C,D,e⟩ := rational_fit h
  obtain ⟨u,rfl⟩ := represent A
  obtain ⟨v,rfl⟩ := represent B
  obtain ⟨w,rfl⟩ := represent C
  obtain ⟨z,rfl⟩ := represent D
  exact ⟨⟨u,v,w,z,(x,y)⟩,(check_iff _ _ _ _).mpr e⟩

theorem of_card {n : ℕ} {q : Fin 8 → ℤ} {r : ℚ} {v : RCard}
    (h : check v n q r) : Witness (geom (grid n q)) (r:ℝ) := by
  obtain ⟨a,b,c⟩ := (check_iff _ _ _ _).mp h
  exact ⟨_,_,_,_,_,a,b,fun i => inside_of_signs (c i)⟩

theorem common_table {n : ℕ} {r : ℚ}
    (h : ∀ q, (∀ i, |q i| ≤ (n:ℤ)) → screenQ n q →
      localQ n q ∨ ∃ v, check v n q r) :
    ∃ cards, accept n r cards = true := by
  classical
  have next (q : Fin 8 → ℤ) :
      ∃ v, (∀ i, |q i| ≤ (n:ℤ)) → screenQ n q → ¬ localQ n q → check v n q r := by
    by_cases a : (∀ i, |q i| ≤ (n:ℤ)) ∧ screenQ n q ∧ ¬localQ n q
    · obtain ⟨v,e⟩ := (h q a.1 a.2.1).resolve_left a.2.2
      exact ⟨v,fun _ _ _ => e⟩
    exact ⟨⟨0,0,0,0,0⟩,fun b c d => (a ⟨b,c,d⟩).elim⟩
  choose m hm using next
  refine ⟨(inputs n).toList.map m,accept_iff.mpr ?_⟩
  intro q b s
  by_cases k : localQ n q
  · exact Or.inl k
  exact Or.inr ⟨m q,List.mem_map.mpr
    ⟨q,Finset.mem_toList.mpr ((mem_inputs n q).mpr b),rfl⟩,hm q b s k⟩
#print axioms common_table
#print axioms of_pass
#print axioms of_card
end Five.Box7
