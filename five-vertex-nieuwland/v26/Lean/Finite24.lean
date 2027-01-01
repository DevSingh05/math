import Retain24
/-! After eliminating the weights, only a finite list of affine
upper bounds remains for the scale at each spread budget. -/
noncomputable section
namespace Five.Finite24
open Tetra FourVertex Tetra.Expansion Eliminate24 Envelope24 Seven24
open Stack23 (polygon)
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
variable {W D : Plane} {Y : Envelope24.Panel} {s b : ℝ}

def cap (r : Line) (b : ℝ) := -(b*r.2.1+r.2.2)/r.1
def test (W D : Plane) (Y : Envelope24.Panel) (s b : ℝ) :=
  ∀ r ∈ lines W D Y, 0 < r.1 → s ≤ cap r b

lemma zero (p : 0≤b) (q : b≤1) : spread W D Y 0 b := by
  refine ⟨0,le_rfl,by linarith,0,fun i => ⟨0,le_rfl,by linarith,0,le_rfl,le_rfl,?_⟩⟩
  simp

theorem criterion (ps : 0≤s) (p : 0≤b) (q : b≤1) :
    spread W D Y s b ↔ test W D Y s b := by
  rw [←Envelope24.exact ps]
  constructor
  · intro f r k z
    have t := f r k
    rw [val2] at t
    exact (le_div_iff₀ z).mpr (by linarith only [t])
  intro g r k
  rw [val2]
  rcases lt_or_ge 0 r.1 with a|a
  · linarith only [(le_div_iff₀ a).mp (g r k a)]
  have t := (Envelope24.exact (W:=W) (D:=D) (Y:=Y) le_rfl).mpr (zero p q) r k
  rw [val2,zero_mul,zero_add] at t
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ps a) t

theorem contact (p : 0≤b) (q : b≤1)
    (large : ∃ s : ℝ, 0≤s ∧ ¬ spread W D Y s b) :
    ∃ r ∈ lines W D Y, 0 < r.1 ∧
      IsGreatest {s | 0≤s ∧ spread W D Y s b} (cap r b) := by
  classical
  obtain ⟨s,u,m⟩ := large
  rw [criterion u p q,test] at m
  push Not at m
  obtain ⟨r,i,h,_⟩ := m
  let S := (lines W D Y).toFinset.filter (fun j => 0<j.1)
  have mem (z : Line) : z∈S ↔ z∈lines W D Y ∧ 0<z.1 := by simp [S]
  obtain ⟨j,v,a⟩ := Finset.exists_min_image S (fun j => cap j b) ⟨r,(mem r).mpr ⟨i,h⟩⟩
  obtain ⟨l,t⟩ := (mem j).mp v
  have z := (criterion (Y:=Y) (W:=W) (D:=D) le_rfl p q).mp (zero p q) j l t
  refine ⟨j,l,t,⟨z,(criterion z p q).mpr (fun k e d => a k ((mem k).mpr ⟨e,d⟩))⟩,?_⟩
  rintro x ⟨k,w⟩
  exact (criterion k p q).mp w j l t

theorem budget {s t b d u v : ℝ} (ps : 0≤s) (pt : 0≤t)
    (f : spread W D Y s b) (g : spread W D Y t d)
    (hu : 0≤u) (hv : 0≤v) (e : u+v=1) :
    spread W D Y (u*s+v*t) (u*b+v*d) := by
  have a := (Envelope24.exact ps).mpr f
  have c := (Envelope24.exact pt).mpr g
  refine (Envelope24.exact (add_nonneg (mul_nonneg hu ps) (mul_nonneg hv pt))).mp ?_
  intro r k
  have h := mul_nonpos_of_nonneg_of_nonpos hu (a r k)
  have i := mul_nonpos_of_nonneg_of_nonpos hv (c r k)
  rw [val2] at h i ⊢
  linarith only [h,i,congrArg (·*r.2.2) e]

theorem whole (p : 0≤s) :
    test W D Y s 1 ↔ Triple22.fit (polygon 0 1 W D) Y s := by
  rw [←criterion p zero_le_one le_rfl]
  exact Retain24.full zero_lt_one
#print axioms criterion
#print axioms contact
#print axioms budget
#print axioms whole
end Five.Finite24
