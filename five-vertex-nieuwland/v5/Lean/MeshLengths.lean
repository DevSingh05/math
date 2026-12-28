import MeshDefs

/-! Necessary integer tests on the diameter-five grid. -/
namespace Five.Mesh
open Cells
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private def lattice (z : Fin 8 → ℤ) : Vertex → Fin 3 → ℤ :=
  ![![0,0,0],![5,0,0],![z 0,z 1,0],![z 2,z 3,z 4],![z 5,z 6,z 7]]

private def lengthZ (z : Fin 8 → ℤ) (e : Edge) : ℤ :=
  let d (k : Fin 3) := lattice z e.val.2 k - lattice z e.val.1 k
  d 0^2+d 1^2+d 2^2

private theorem coordZ (z : Fin 8 → ℤ) (i : Vertex) (k : Fin 3) :
    data (grid 5 z) i k = (lattice z i k:ℝ)/5 := by
  fin_cases i <;> fin_cases k <;> norm_num [data,grid,lattice]

private theorem scaleZ (z : Fin 8 → ℤ) (e : Edge) :
    (lengthZ z e : ℝ) = 25 * len (data (grid 5 z)) e := by
  simp only [lengthZ,len,coordZ,Int.cast_add,Int.cast_pow,Int.cast_sub]
  ring

private theorem injectZ {z : Fin 8 → ℤ} (hz : allowed 5 z) :
    Function.Injective (lengthZ z) := by
  intro i j he
  by_contra ne
  apply hz.2.2.2.2 i j ne
  have f := congrArg (Int.cast : ℤ → ℝ) he
  rw [scaleZ,scaleZ] at f
  linarith only [f]

private theorem length_lt {z : Fin 8 → ℤ} (hz : allowed 5 z)
    (e : Edge) (p : 1 < e.val.2) : lengthZ z e < 25 := by
  have h := hz.2.1.2.2.1 e.val.1 e.val.2 p
  rw [Fin.sum_univ_three] at h
  have q : len (data (grid 5 z)) e < 1 := by simpa only [len,sq] using h
  have r : (lengthZ z e : ℝ) < 25 := by rw [scaleZ];linarith
  exact_mod_cast r

private theorem radius_lt {z : Fin 8 → ℤ} (hz : allowed 5 z)
    (j : Vertex) (p : 2 < j) :
    lattice z j 1 ^ 2+lattice z j 2 ^ 2 < (z 1)^2 := by
  have h := hz.2.1.2.2.2 j p
  rw [coordZ,coordZ] at h
  have q : ((lattice z j 1:ℝ)^2+(lattice z j 2:ℝ)^2) < (z 1:ℝ)^2 := by
    norm_num [grid] at h
    linarith only [h]
  exact_mod_cast q

private theorem axis_pos {x y z : ℤ} (h : (x-5)^2+y^2+z^2 < 25) : 0 < x := by
  nlinarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z]

private theorem nonzero {z : Fin 8 → ℤ} (hz : allowed 5 z) : z 4 ≠ 0 ∧ z 7 ≠ 0 := by
  have left := hz.2.2.1 4
  have right := hz.2.2.1 3
  constructor
  · intro h
    apply left
    norm_num [cut,Fin.succAbove,data,grid,h]
  · intro h
    apply right
    norm_num [cut,Fin.succAbove,data,grid,h]

private def e02 : Edge := ⟨(0,2),by decide⟩
private def e12 : Edge := ⟨(1,2),by decide⟩
private def e03 : Edge := ⟨(0,3),by decide⟩
private def e13 : Edge := ⟨(1,3),by decide⟩
private def e23 : Edge := ⟨(2,3),by decide⟩
private def e04 : Edge := ⟨(0,4),by decide⟩
private def e14 : Edge := ⟨(1,4),by decide⟩
private def e24 : Edge := ⟨(2,4),by decide⟩
private def e34 : Edge := ⟨(3,4),by decide⟩

private def lp := [e02,e12,e03,e13,e23]
private def lq := [e02,e12,e04,e14,e24]
private def all := [e02,e12,e03,e13,e23,e04,e14,e24,e34]
private theorem list_p (z : Fin 8 → ℤ) :
    ds (z 0) (z 1) (z 2,z 3,z 4) = lp.map (lengthZ z) := by
  simp [lp,e02,e12,e03,e13,e23,ds,lengthZ,lattice]
private theorem list_q (z : Fin 8 → ℤ) :
    ds (z 0) (z 1) (z 5,z 6,z 7) = lq.map (lengthZ z) := by
  simp [lq,e02,e12,e04,e14,e24,ds,lengthZ,lattice]
private theorem list_end (z : Fin 8 → ℤ) :
    sep (z 2,z 3,z 4) (z 5,z 6,z 7) = lengthZ z e34 := by
  simp [e34,sep,lengthZ,lattice]
  ring
private theorem list_all (z : Fin 8 → ℤ) :
    edges (z 0) (z 1) (z 2,z 3,z 4) (z 5,z 6,z 7) = all.map (lengthZ z) := by
  rw [edges,list_p,list_q,list_end]
  rfl

private theorem all_small {z : Fin 8 → ℤ} (hz : allowed 5 z)
    (l : List Edge) (ok : ∀ e ∈ l, 1 < e.val.2) :
    ∀ d ∈ l.map (lengthZ z), d < 25 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  exact length_lt hz e (ok e he)

/-- Every real grid point in the open normalized chart satisfies the
integer restrictions used by the denominator-five enumeration. The fixed
edge 01 has squared integer length 25, strictly above all nine others. -/
theorem necessary {z : Fin 8 → ℤ} (hz : Cells.allowed 5 z) :
    conditions (z 0) (z 1) (z 2,z 3,z 4) (z 5,z 6,z 7) := by
  have a : 0 < z 0 := by
    apply axis_pos (y:=z 1) (z:=0)
    simpa [e12,lengthZ,lattice] using length_lt hz e12 (by decide)
  have b : 0 < z 1 := by
    have h := hz.2.1.1
    norm_num [grid] at h
    have p : 0 < (z 1:ℝ) := by linarith only [h]
    exact_mod_cast p
  have x : 0 < z 2 := by
    apply axis_pos (y:=z 3) (z:=z 4)
    simpa [e13,lengthZ,lattice] using length_lt hz e13 (by decide)
  have y : 0 < z 5 := by
    apply axis_pos (y:=z 6) (z:=z 7)
    simpa [e14,lengthZ,lattice] using length_lt hz e14 (by decide)
  have nd := injectZ hz
  unfold conditions point
  rw [list_p,list_q,list_end,list_all]
  refine ⟨a,b,⟨x,(nonzero hz).1,?_,?_,?_⟩,⟨y,(nonzero hz).2,?_,?_,?_⟩,
    length_lt hz e34 (by decide),?_⟩
  · exact radius_lt hz 3 (by decide)
  · exact all_small hz lp (by decide +kernel)
  · exact List.Nodup.map nd (by decide +kernel)
  · exact radius_lt hz 4 (by decide)
  · exact all_small hz lq (by decide +kernel)
  · exact List.Nodup.map nd (by decide +kernel)
  · exact List.Nodup.map nd (by decide +kernel)

#print axioms necessary
end Five.Mesh
