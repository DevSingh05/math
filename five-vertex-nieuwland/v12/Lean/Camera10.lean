import AngleAttempt

/-! For each camera law, certify a continuous box with rounding margin.
An optional negative certificate applies to the two specific central
orientations only. -/
namespace Five.Camera10
open Cam Tetra FourVertex Cells Box7.Pack
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

def fullTest (f : Trial) : Prop :=
  Valid f ∧ ∀ i, f.block.lo i < f.block.hi i
instance (f : Trial) : Decidable (fullTest f) := by unfold fullTest;infer_instance

def check (g : Frozen.Case) : Prop := fullTest g.trial ∧ Frozen.verified g
instance (g) : Decidable (check g) := by unfold check;infer_instance

noncomputable section

def covered (f : Trial) : Prop :=
  (∀ i, f.block.lo i < f.block.hi i) ∧
  ∀ x : Cells.E, region f.block x →
    Meter.Full (geom x) ∧ Witness (geom x) 1.00722384 ∧
    Origin.scale+13000/1000000000000 < number (hull (geom x)) ∧
    passes (hull (geom x)) (Origin.scale+13000/1000000000000)

lemma continuous_box {f : Trial} (h : fullTest f) : covered f := by
  refine ⟨h.2,fun x m => ?_⟩
  obtain ⟨dim,k⟩ := Cam.clear h.1.2 h.1.1 m
  exact ⟨dim,Cam.real_box h.1.2 m,k⟩

def contrast (g : Frozen.Case) : Prop :=
  covered g.trial ∧
  Frozen.atCorner g.trial.block g.point ∧
  region g.trial.block (grid 1000000000000 g.point) ∧
  Witness (Frozen.shape g.point) 1.00722384 ∧
  ∀ s : ℝ, 1.00722369 ≤ s → ¬Frozen.frozenFit g.trial.policy (Frozen.shape g.point) s

lemma negative {g : Frozen.Case} (h : check g) : contrast g := by
  have m : region g.trial.block (grid 1000000000000 g.point) := by
    intro i
    have p : (g.trial.block.lo i:ℝ) ≤ g.point i ∧ (g.point i:ℝ) ≤ g.trial.block.hi i := by
      have e : g.trial.block.lo i ≤ g.point i ∧ g.point i ≤ g.trial.block.hi i := by
        obtain ⟨k,t⟩ := h.2.1 i
        omega
      exact_mod_cast e
    norm_num [grid]
    constructor <;> linarith only [p]
  refine ⟨continuous_box h.1,h.2.1,m,real_box h.1.1.2 m,?_⟩
  rintro s big ⟨t,b⟩
  rw [Frozen.at_zero,Frozen.at_zero] at b
  exact Frozen.obstruction h.2.2 (by norm_num [Frozen.cut,Cam.D] at big ⊢;exact big) t b

#print axioms continuous_box
#print axioms negative
end
end Five.Camera10
