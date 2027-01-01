import Stress19
/-! The same assignment passes at the center and all corners.
At a strict interior point no assignment with that lift passes.
Changing the selected poles restores strict improvement. -/
noncomputable section
namespace Five.Stress19
open Lift19 Gram18 Real
set_option maxHeartbeats 9800000
set_option maxRecDepth 50000

def innerA : ℚ := 1801/10240
def innerH : ℚ := 159/10240
def innerD : ℚ := 8304/10240
def innerE : ℚ := -320/10240
def innerT : ℚ := 328/10240
def other : Choice := ![true,false,false]
def signs : Side := ![0,-1,-1]
def next : Order := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

lemma bad : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
    ¬test innerA innerH innerD innerE innerT z ![i,j,k] := by decide +kernel

theorem fails (σ : Order) :
    ¬reaches innerA innerH innerD innerE innerT Grid16.trial (7/16) b σ := by
  rw [transfer _ _ _ _ _ z b σ q]
  have g := bad (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have e : ![σ 0,σ 1,σ 2]=(σ : Fin 3 → Fin 3) := by funext i;fin_cases i <;> rfl
  rwa [e] at g

theorem repair :
    reaches innerA innerH innerD innerE innerT Grid16.trial (7/16) other next := by
  rw [transfer _ _ _ _ _ signs other next (by intro i;fin_cases i <;> norm_num [signs,step,other,val])]
  decide +kernel

theorem stress :
    (∀ i j k l m, hit i j k l m) ∧
    test (91/512) (7/512) (400/512) (-16/512) (24/512) z assign ∧
    (∀ σ : Order, ¬reaches innerA innerH innerD innerE innerT Grid16.trial (7/16) b σ) ∧
    Lift19.wins innerA innerH innerD innerE innerT := by
  exact ⟨corners,middle,fails,7/16,by norm_num,by norm_num,other,next,repair⟩
#print axioms fails
#print axioms repair
#print axioms stress
end Five.Stress19
