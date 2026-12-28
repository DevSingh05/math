import SpikeChord
import SpikeTouch
import SpikeDegree
import SpikeClassify
import SpikeRows

noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Every algebraic-spike chart obstructs strict simultaneous growth. -/
theorem classified {m : ℝ} (h : Root m) (t : Pattern) (ht : t ∈ allCases)
    (x y : ℝ) (hx : unit x) (hy : unit y)
    (hw : stochastic (chart t x y)) (u v : Row) : ¬ grows m (chart t x y) u v := by
  simp only [allCases,List.mem_cons] at ht
  rcases ht with rfl | rfl | rfl | cover
  · exact first h x y u v
  · exact second h x y u v
  · exact touch h x y hx hy u v
  · exact ordinary h t cover (degree m t) x y hx hy hw u v

/-- The squared expansion factor of a stochastic matrix on a plane cannot
strictly exceed 4/(4-m) at the critical equilateral-based pyramid. -/
theorem upper (m : ℝ) (root : m*(4-m)^2=4) (lo : 0.29072<m) (hi : m<0.29073)
    (W : I → Row) (hw : stochastic W) (u v : Row) : ¬ grows m W u v := by
  intro hg
  have h : Root m := ⟨root,lo,hi⟩
  obtain ⟨U,hU,hs,g⟩ := Reduce.sparsify h W u v hw hg
  obtain ⟨t,ht,V,a,b,hV,supp,expansion⟩ := Cover.classify_growth hU hs g
  have valid := List.all_eq_true.mp allLegal t ht
  obtain ⟨x,y,hx,hy,rfl⟩ := solve_rows V t valid hV supp
  exact classified h t ht x y hx hy hV a b expansion

#print axioms upper
end Tetra.Spike
