import FarOrder
import FarSound
namespace Tetra
open Far

theorem far_interpolate (ht : ∀ s ∈ roots, Valid s) (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (bounds : ∀ i j, 0 ≤ e i j ∧ e i j ≤ 1)
    (short : e 0 2 ≤ 82/100 ∨ e 2 3 ≤ 82/100)
    (ha : e 0 2 ≤ e 0 3) (hb : e 0 2 ≤ e 1 2) (hc : e 0 2 ≤ e 1 3) :
    Thin e ∨ Impossible e ∨ Expands e (103/100) := by
  have ranges : ∀ i, 0 ≤ gaps e i ∧ gaps e i ≤ 1 := by
    intro i; fin_cases i <;> simp [gaps] <;> exact (bounds _ _).symm
  have r : 9/50 ≤ gaps e 0 ∨ 9/50 ≤ gaps e 4 := by
    rcases short with a|a
    · left; change 9/50 ≤ 1 - e 0 2; linarith
    · right; change 9/50 ≤ 1 - e 2 3; linarith
  have ord : ∀ i, i ≠ 4 → gaps e i ≤ gaps e 0 := by
    intro i ne; fin_cases i <;> simp [gaps] at * <;> linarith only [ha,hb,hc]
  obtain ⟨s,hs,inS⟩ := cover _ ranges r ord
  have result := interpret (ht s hs) inS
  rwa [reassemble e rd ab] at result

end Tetra
