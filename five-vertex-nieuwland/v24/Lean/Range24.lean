import Planes24
/-! A dual formula for the minimum spread at a prescribed scale.
An active row, or the zero floor, certifies that the returned range
cannot be shortened by changing the translation. -/
noncomputable section
namespace Five.Range24
open Tetra FourVertex Real Eliminate24 Seven24 Envelope24
set_option maxHeartbeats 4100000
set_option maxRecDepth 30000

def cost (s : ℝ) (r : Line) := (s*r.1+r.2.2)/(-r.2.1)
def bounds (W D : Plane) (Y : Envelope24.Panel) (s : ℝ) : Finset ℝ :=
  insert 0 (((lines W D Y).filter (fun r => decide (r.2.1<0))).map (cost s)).toFinset
lemma included (W D : Plane) (Y : Envelope24.Panel) (s : ℝ) : 0∈bounds W D Y s :=
  Finset.mem_insert_self _ _
def required (W D : Plane) (Y : Envelope24.Panel) (s : ℝ) :=
  (bounds W D Y s).max' ⟨0,included _ _ _ _⟩

variable {W D : Plane} {Y : Envelope24.Panel} {s b : ℝ}

theorem sharp (p : 0≤s) (ok : spread W D Y s 1) :
    IsLeast {b | 0≤b ∧ b≤1 ∧ spread W D Y s b} (required W D Y s) := by
  let B := required W D Y s
  have low (b : ℝ) (g : 0≤b) (k : spread W D Y s b) : B≤b := by
    apply Finset.max'_le
    intro x v
    simp only [bounds,Finset.mem_insert,List.mem_toFinset,List.mem_map,
      List.mem_filter,decide_eq_true_eq] at v
    rcases v with rfl|⟨r,⟨i,z⟩,rfl⟩
    · exact g
    have h := (Envelope24.exact p).mpr k r i
    rw [val2] at h
    apply (div_le_iff₀ (neg_pos.mpr z)).mpr
    linarith only [h]
  have n : 0≤B := Finset.le_max' _ _ (included _ _ _ _)
  have u := low 1 zero_le_one ok
  refine ⟨⟨n,u,(Envelope24.exact p).mp ?_⟩,fun b t => low b t.1 t.2.2⟩
  intro r i
  rw [val2]
  rcases lt_or_ge r.2.1 0 with h|h
  · have e : cost s r ∈ bounds W D Y s := by
      rw [bounds]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨r,by simp [i,h],rfl⟩))
    have a : cost s r ≤ required W D Y s := Finset.le_max' _ _ e
    linarith only [(div_le_iff₀ (neg_pos.mpr h)).mp a]
  have v := (Envelope24.exact p).mpr ok r i
  rw [val2] at v
  exact le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right u h) le_rfl)) v

theorem minimal (p : 0≤s) (ok : Triple22.fit (Stack23.polygon 0 1 W D) Y s) :
    IsLeast {b | 0≤b ∧ b≤1 ∧ Retain24.band 0 1 W D Y s b} (required W D Y s) :=
  sharp p ((Retain24.full zero_lt_one).mpr ok)
#print axioms sharp
#print axioms minimal
end Five.Range24
