import FarOrder
import FarSound
namespace Tetra
open Far

theorem far_interpolate (ht : ∀ s ∈ roots, Valid s) (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (bounds : ∀ i j, 0 ≤ e i j ∧ e i j ≤ 1)
    (short : e 0 2 ≤ 2401/2500 ∨ e 2 3 ≤ 2401/2500)
    (ha : e 0 2 ≤ e 0 3) (hb : e 0 2 ≤ e 1 2) (hc : e 0 2 ≤ e 1 3)
    (a : ℝ) (pa : 0 ≤ a) (mn : e 0 2 = a^2 ∨ e 2 3 = a^2) :
    Narrow e ∨ Impossible e ∨ StrongGain e a ∨ Neighborhood e := by
  have ranges : ∀ i, 0 ≤ gaps e i ∧ gaps e i ≤ 1 := by
    intro i; fin_cases i <;> simp [gaps] <;> exact (bounds _ _).symm
  have r : 99/2500 ≤ gaps e 0 ∨ 99/2500 ≤ gaps e 4 := by
    rcases short with a|a
    · left; change 99/2500 ≤ 1 - e 0 2; linarith
    · right; change 99/2500 ≤ 1 - e 2 3; linarith
  have ord : ∀ i, i ≠ 4 → gaps e i ≤ gaps e 0 := by
    intro i ne; fin_cases i <;> simp [gaps] at * <;> linarith only [ha,hb,hc]
  obtain ⟨s,hs,inS⟩ := cover _ ranges r ord
  have result := interpret (ht s hs) inS a pa (by simpa [gaps] using mn)
  rwa [reassemble e rd ab] at result

end Tetra
