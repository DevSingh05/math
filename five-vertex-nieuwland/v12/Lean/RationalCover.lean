import Reuse
import ScaleCheck

/-! A finite certificate with a rational verifier. No certificate
satisfying the global test is asserted here. The statement includes
rigidity in addition to the universal comparison with the contact value. -/
namespace Five.Box7
open Filter Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

structure Certificate where
  ticket : ScaleCheck.Ticket
  z : ℚ
  r : ℚ
  cards : List RCard

def guard (n : ℕ) (c : Certificate) : Bool :=
  decide (8700000 ≤ n ∧ ScaleCheck.valid c.ticket c.z ∧ c.z + 13000*(1/(n:ℚ)) ≤ c.r)

def verify (n : ℕ) (c : Certificate) : Bool :=
  guard n c && accept n c.r c.cards

theorem sound {n : ℕ} {c : Certificate} (m : verify n c = true) : Sharp := by
  rw [verify,Bool.and_eq_true,guard,decide_eq_true_eq] at m
  obtain ⟨⟨a,v,b⟩,k⟩ := m
  have e := (ScaleCheck.exact_check c.z).mp ⟨c.ticket,v⟩
  have l : (c.z:ℝ)+13000*(1/(n:ℝ)) ≤ (c.r:ℝ) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr b
    push_cast at q; exact q
  exact rational_sound (by exact_mod_cast a) ((add_lt_add_left e _).trans_le l) k

theorem uniform (h : Sharp) : ∃ c : Certificate, ∀ᶠ n : ℕ in atTop, verify n c = true := by
  obtain ⟨t,r,L,p,a,b⟩ := menu h
  obtain ⟨z,e,g⟩ := exists_rat_btwn
    (show Origin.scale < (r:ℝ)-13000*t by linarith only [a])
  obtain ⟨ticket,u⟩ := (ScaleCheck.exact_check z).mpr e
  refine ⟨⟨ticket,z,r,L⟩,?_⟩
  obtain ⟨N,j⟩ := exists_nat_gt (1/t)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 8700000] with n k m
  have pn : (0:ℝ)<n := by exact_mod_cast (by omega : (0:ℕ)<n)
  have small : 1/(n:ℝ) ≤ t := (div_le_iff₀ pn).mpr (by
    rw [mul_comm];exact ((div_lt_iff₀ p).mp (j.trans_le (by exact_mod_cast k))).le)
  have upper : (z:ℝ)+13000*(1/(n:ℝ)) ≤ r := by linarith only [g,small]
  have rat : z+13000*(1/(n:ℚ)) ≤ r := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast; exact upper
  rw [verify,Bool.and_eq_true,guard,decide_eq_true_eq]
  exact ⟨⟨m,u,rat⟩,reuse b pn small⟩

theorem uniform_iff : Sharp ↔ ∃ c : Certificate, ∀ᶠ n : ℕ in atTop, verify n c = true := by
  refine ⟨uniform,?_⟩
  rintro ⟨c,m⟩
  obtain ⟨n,k⟩ := m.exists
  exact sound k

theorem single_iff : Sharp ↔ ∃ (n : ℕ) (c : Certificate), verify n c = true := by
  refine ⟨?_,by rintro ⟨n,c,k⟩;exact sound k⟩
  intro h
  obtain ⟨c,m⟩ := uniform h
  obtain ⟨n,k⟩ := m.exists
  exact ⟨n,c,k⟩

theorem direct :
    (Target ∧ ∀ P : Solid, Meter.Full P →
      FourVertex.number (hull P) ≤ Origin.scale → SameShape P) ↔
    ∃ (n : ℕ) (c : Certificate), verify n c = true :=
  sharp_iff.symm.trans single_iff

theorem original (fixed : polyhedron.nieuwland ≤ Origin.scale) :
    (OriginalClaim ∧ ∀ P : Solid, Meter.Full P →
      FourVertex.number (hull P) ≤ polyhedron.nieuwland → SameShape P) ↔
    ∃ (n : ℕ) (c : Certificate), verify n c = true :=
  (fixed_iff fixed).symm.trans single_iff

#print axioms single_iff
#print axioms uniform_iff
#print axioms direct
#print axioms original
end Five.Box7
