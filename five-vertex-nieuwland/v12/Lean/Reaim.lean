import SheetSound
namespace Five.Reaim
open Tetra FourVertex Box7 Box7.Pack Atlas Cells Lift10 Cam.Frozen
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000


def box31146 : Box :=
  ⟨![299098229006,570290865386,36560231631,-169476423962,261870333337,629708422985,-335801086425,-263138545732],
   ![339278583204,571133789063,500000000000,-56636924754,263138545730,823782179374,-304498403696,0]⟩
def view31146 : Diamond9.View :=
  ⟨(1),(0),(99/101),(20/101),1,3⟩
def law31146 : Sheet :=
  .hinge 7 (.aim (6561/32000) (8/125)) (.aim (-27/1000) (77/625))
theorem checked31146 : Five.Lift10.ok box31146 view31146 law31146 := by decide +kernel
#print axioms checked31146

def sample (b : Bool) : Node := if b then ![299098229006,570290865386,36560231631,-169476423962,261870333337,823782179374,-335801086425,0]
  else ![299098229006,570290865386,500000000000,-169476423962,261870333337,629708422985,-335801086425,-263138545732]
theorem inside : ∀ b, InBox (sample b) box31146 := by unfold InBox;decide +kernel
theorem thick : Cam.rich box31146 := by decide +kernel
theorem positive {x : Cells.E} (h : Cam.region box31146 x) :
    Meter.Full (geom x) ∧ (R:ℝ) ≤ number (hull (geom x)) := by
  have j := VerifiedBoxes.independent_base (Cam.near_mem h)
    (show 0 < (box31146.lo 1:ℚ)/1000000000000 from div_pos (by exact_mod_cast thick.1) (by norm_num))
    (show 0 < (box31146.lo 4:ℚ)/1000000000000 from div_pos (by exact_mod_cast thick.2) (by norm_num))
  exact ⟨j,(Lift10.clear checked31146 h j).1⟩
theorem extreme (b : Bool) : Passage5.Extreme (geom (grid N (sample b))) := by
  have chk : ∀ w : Bool, ∀ i : Vertex, ∃ l : Fin 3, ∃ s : Bool,
      ∀ j : Fin 4, (if s then (1:ℚ) else -1) * gridQ N (sample w) (i.succAbove j) l <
        (if s then (1:ℚ) else -1) * gridQ N (sample w) i l := by decide +kernel
  let P := geom (grid N (sample b))
  have coords (i : Vertex) (l : Fin 3) : (gridQ N (sample b) i l : ℝ) = P i l := by
    unfold P;rw [←gridQ_cast];fin_cases l <;> rfl
  intro i m
  obtain ⟨l,s,t⟩ := chk b i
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


def cert0 : Cert := ⟨![(-533264, -1000000),(729789, 896929),(-196525, 103071)],![4,2,2],![0,2,4]⟩
def cert1 : Cert := ⟨![(-533264, -1000000),(729789, 896929),(-196525, 103071)],![4,2,2],![3,2,0]⟩
def cert2 : Cert := ⟨![(-533264, -1000000),(729789, 896929),(-196525, 103071)],![4,2,2],![4,2,3]⟩
def cert3 : Cert := ⟨![(172, 212),(-1000000, 524466),(999828, -524678)],![2,0,1],![0,4,2]⟩

noncomputable section
def wall (b : Bool) (i : Vertex) : Plane :=
  let p := geom (grid N (sample b)) i
  (p 0,p 1)
def plug (b : Bool) (s t : ℝ) (i : Vertex) : Plane :=
  let p := geom (grid N (sample b)) i
  ((99*p 1+20*p 2)/101, s*p 0+t*(99*p 2-20*p 1)/101)
def fits (b : Bool) (s t : ℝ) : Prop :=
  ∃ d : Plane, ∀ i, plug b s t i + d ∈ convexHull ℝ (Set.range (wall b))

lemma price_row {b : Bool} {s t : ℝ} (f : fits b s t) (c : Cert)
    (cx : (c.w 0).1 + (c.w 1).1 + (c.w 2).1 = 0)
    (cy : (c.w 0).2 + (c.w 1).2 + (c.w 2).2 = 0)
    (high : ∀ j i, eval (c.w j) (wall b i) ≤ eval (c.w j) (wall b (c.top j))) :
    eval (c.w 0) (plug b s t (c.bottom 0)) + eval (c.w 1) (plug b s t (c.bottom 1)) +
    eval (c.w 2) (plug b s t (c.bottom 2)) ≤ eval (c.w 0) (wall b (c.top 0)) +
    eval (c.w 1) (wall b (c.top 1)) + eval (c.w 2) (wall b (c.top 2)) := by
  obtain ⟨d,h⟩ := f
  have k (j) := Cam.Frozen.support (high j) (h (c.bottom j))
  have l := add_le_add (add_le_add (k 0) (k 1)) (k 2)
  have z := Cam.Frozen.zero c.w cx cy d
  simp only [Cam.Frozen.eval,Prod.fst_add,Prod.snd_add] at l z ⊢
  linarith only [l,z]

theorem impossible {s t : ℝ} (unit : s^2+t^2=1) (f : ∀ b, fits b s t) : False := by
  have c0 := price_row (f false) cert0 (by decide +kernel) (by decide +kernel)
    (by intro j i;fin_cases j <;> fin_cases i <;>
          norm_num [cert0,Cam.Frozen.eval,wall,geom,grid,data,sample,N])
  norm_num [cert0,Cam.Frozen.eval,plug,wall,geom,grid,data,sample,N] at c0
  have c1 := price_row (f false) cert1 (by decide +kernel) (by decide +kernel)
    (by intro j i;fin_cases j <;> fin_cases i <;>
          norm_num [cert1,Cam.Frozen.eval,wall,geom,grid,data,sample,N])
  norm_num [cert1,Cam.Frozen.eval,plug,wall,geom,grid,data,sample,N] at c1
  have c2 := price_row (f false) cert2 (by decide +kernel) (by decide +kernel)
    (by intro j i;fin_cases j <;> fin_cases i <;>
          norm_num [cert2,Cam.Frozen.eval,wall,geom,grid,data,sample,N])
  norm_num [cert2,Cam.Frozen.eval,plug,wall,geom,grid,data,sample,N] at c2
  have c3 := price_row (f true) cert3 (by decide +kernel) (by decide +kernel)
    (by intro j i;fin_cases j <;> fin_cases i <;>
          norm_num [cert3,Cam.Frozen.eval,wall,geom,grid,data,sample,N])
  norm_num [cert3,Cam.Frozen.eval,plug,wall,geom,grid,data,sample,N] at c3
  nlinarith only [unit,c0,c1,c2,c3,
    mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c1),
    mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c2),
    mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c3),
    mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c2),
    mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c3),
    mul_nonneg (sub_nonneg.mpr c2) (sub_nonneg.mpr c3)]
#print axioms impossible
#print axioms extreme
#print axioms positive
end
end Five.Reaim
