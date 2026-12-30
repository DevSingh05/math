import ContactLimit13
/-! The largest feasible scale, with contact permitted, equals the
largest scale among the finite tickets over two closed disks. -/
noncomputable section
namespace Five.Disk13
open Tetra FourVertex Panel13 Vertex13
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

def values (P : Solid) : Set ℝ :=
  {r | ∃ (h d : Disk) (b : Bool) (j : Ticket),
       valid (H P h) (Q P d b) j ∧ r = Real.sqrt (sqr (answer (H P h) (Q P d b) j))}

theorem upper {P : Solid} (f : Meter.Full P) {r : ℝ}
    (h : r ∈ values P) : r ≤ number (hull P) := by
  obtain ⟨a,d,b,j,k,rfl⟩ := h
  rcases le_or_gt (sqr (answer (H P a) (Q P d b) j)) 0 with m|m
  · rw [Real.sqrt_eq_zero_of_nonpos m]
    exact le_trans zero_le_one (Uniform.above_one P f).le
  have fit : fits (H P a) (Q P d b) (answer (H P a) (Q P d b) j) :=
      (agrees (wide_image f (plane a)) _).mp k.2
  exact Five.lower f (Real.sqrt_pos.mpr m) (recover fit m)

theorem largest {P : Solid} (f : Meter.Full P) :
    IsGreatest (values P) (number (hull P)) := by
  obtain ⟨h,d,b,z,m,e⟩ := remove P (Contact13.attain P f)
  obtain ⟨j,t,g⟩ := Panel13.maximum (wide_image f (plane h)) (wide_image f (right d b))
  let value := Real.sqrt (sqr (answer (H P h) (Q P d b) j))
  have w : value ∈ values P := ⟨h,d,b,j,t,rfl⟩
  have r : number (hull P) ≤ value := Real.le_sqrt_of_sq_le (e.symm.trans_le (g z m))
  exact ⟨(le_antisymm r (upper f w)).symm ▸ w,fun _ k => upper f k⟩

theorem at_least {P : Solid} (f : Meter.Full P) {s : ℝ} (ps : 0<s) :
    s ≤ number (hull P) ↔ ∃ (h d : Disk) (b : Bool) (j : Ticket),
       valid (H P h) (Q P d b) j ∧ s^2 ≤ sqr (answer (H P h) (Q P d b) j) := by
  constructor
  · intro l
    obtain ⟨h,d,b,j,t,r⟩ := (largest f).1
    refine ⟨h,d,b,j,t,?_⟩
    have k := pow_le_pow_left₀ ps.le (l.trans_eq r) 2
    rw [Real.sq_sqrt (by unfold sqr;positivity)] at k
    exact k
  rintro ⟨h,d,b,j,t,r⟩
  exact (Real.le_sqrt_of_sq_le r).trans (upper f ⟨h,d,b,j,t,rfl⟩)

#print axioms largest
#print axioms at_least
end Five.Disk13
