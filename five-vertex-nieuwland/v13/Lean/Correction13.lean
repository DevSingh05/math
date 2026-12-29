import Passage12
/-! A regression test for rectangle 7485, frame 665 (zero-based).
The moving vertex (a,h,0) must use both a and h in each support. -/
namespace Five.Correction13
open Tetra FourVertex Box7 Box7.Pack Atlas Cells
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
def B : Box :=
  ⟨![375550084083,66301064719,1573655670,-22106927311,56078828011,500000000001,1,-30594973183],
   ![500000000000,71412183074,250786827835,0,61189946366,999882986607,17853045770,-15297486592]⟩
def f : Aperture11.Frame :=
  ⟨![-51076266/2304018334,-1829208780/2304018334,1399959620/2304018334],
   ![-131652620/2304018334,-1395696516/2304018334,-1828441770/2304018334]⟩
def q : Node := ![500000000000,66301064719,250786827835,0,61189946366,999882986604,1,-15297486592]
def missing : Box := ⟨Function.update B.lo 0 0,Function.update B.hi 0 0⟩
def incomplete : Prop := ∀ i j : Bool, Aperture11.bill missing f
  (((if i then B.hi else B.lo) 0:ℚ)/N) (((if j then B.hi else B.lo) 1:ℚ)/N)
theorem wrongly_accepted : incomplete ∧ ¬Aperture11.ok B f ∧ orthoQ f.u f.v := by
  unfold incomplete
  decide +kernel
theorem member : InBox q B ∧ screenQ N q ∧ order q := by unfold InBox;decide +kernel
def alternative : Spin8.Rot := ⟨-144,130,194,1⟩
theorem available : Spin8.ok ⟨q,q⟩ alternative := by decide +kernel

noncomputable section
def Y (i : Vertex) := Aperture11.val f.v (grid N q) i

theorem wrong_direction {s : ℝ} (hs : 1 ≤ s) :
    ¬ ∃ w : ℝ, ∀ i, 0 ≤ s*Y i+w ∧ s*Y i+w ≤ grid N q 1 := by
  rintro ⟨w,m⟩
  have h := (m 0).2
  have k := (m 2).1
  norm_num [Y,Aperture11.val,Shadow9.dot,embed,f,geom,data,grid,N,q] at h k
  linarith only [hs,h,k]

theorem correct_fit : Witness (geom (grid N q)) (R:ℝ) :=
  Spin8.grid_fit (fun _ => ⟨le_rfl,le_rfl⟩ : InBox q ⟨q,q⟩) available
theorem extreme : Passage5.Extreme (geom (grid N q)) := by
  have chk : ∀ i : Vertex, ∃ l : Fin 3, ∃ s : Bool,
      ∀ j : Fin 4, (if s then (1:ℚ) else -1) * gridQ N q (i.succAbove j) l <
        (if s then (1:ℚ) else -1) * gridQ N q i l := by decide +kernel
  let P := geom (grid N q)
  have coords (i : Vertex) (l : Fin 3) : (gridQ N q i l : ℝ) = P i l := by
    unfold P;rw [←gridQ_cast];fin_cases l <;> rfl
  intro i m
  obtain ⟨l,s,t⟩ := chk i
  let f := (if s then (1:ℝ) else -1) • EuclideanSpace.proj (𝕜:=ℝ) l
  have v (j : Fin 4) : f (P (i.succAbove j)) < f (P i) := by
    have a := (Rat.cast_lt (K:=ℝ)).mpr (t j)
    push_cast at a
    rw [coords,coords] at a
    change (if s then (1:ℝ) else -1)*(P (i.succAbove j) l) <
      (if s then (1:ℝ) else -1)*(P i l)
    cases s <;> simpa using a
  have h : body (P ∘ i.succAbove) ⊆ {x | f x < f (P i)} :=
    convexHull_min (Set.range_subset_iff.mpr v) (convex_halfSpace_lt f.toLinearMap.isLinear _)
  exact (lt_irrefl (f (P i))) (h m)


#print axioms wrongly_accepted
#print axioms member
#print axioms wrong_direction
#print axioms correct_fit
#print axioms extreme
end
end Five.Correction13
