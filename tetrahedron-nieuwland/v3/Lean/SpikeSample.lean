import SpikeReal
noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def sixMap {α β : Type} (f : α → β) (v : Six α) : Six β :=
  ⟨f v.x,f v.y,f v.z,f v.u,f v.v,f v.w⟩

theorem formsReal {m : ℝ} (h : Root m) (t : Six Cub) :
    Tri.fmap (Cub.value m) (forms t) = forms (sixMap (Cub.value m) t) := by
  simp only [Tri.fmap,forms,sixMap,Cub.value_add,Cub.value_sub,Cub.value_mul h,Cub.value_neg]

theorem entryReal {m : ℝ} (h : Root m) (a b : Tri Int) (diag : Bool) :
    Cub.value m (intH a b diag) =
    entry m (Tri.fmap (Int.cast : Int → ℝ) a) (Tri.fmap (Int.cast : Int → ℝ) b) diag := by
  cases diag <;>
    simp only [intH,Cub.value_mul h,Cub.value_add,Cub.value_sub,Cub.value_sc,
      Bool.false_eq_true,ite_false,ite_true,entry,form,dot3,sum3,Tri.fmap] <;>
    norm_num [Cub.value] <;> ring

theorem dataReal {m : ℝ} (h : Root m) (A : Net Int) :
    sixMap (Cub.value m) (intData A) = realData m (mapNet (Int.cast : Int → ℝ) A) := by
  simp only [sixMap,intData,realData,entryReal h,mapNet,Tri.fmap]

theorem atomCast (a j : I) :
    ((atom a j : Int):ℝ)=(atom a j : ℝ) := by
  simp [atom]

theorem gridCast (t : Pattern) (a b : Int) (i j : I) :
    ((layout (α:=Int) 2 a b t i j):ℝ) =
    4*chart t ((a:ℝ)/2) ((b:ℝ)/2) i j := by
  cases t <;> fin_cases i <;>
    norm_num [layout,chart,faceRow,edgeRow,dotRow,atomCast] <;> ring

theorem colsCast (t : Pattern) (a b : Int) :
    mapNet (Int.cast : Int → ℝ) (columns (layout 2 a b t)) =
      scaled (chart t ((a:ℝ)/2) ((b:ℝ)/2)) := by
  simp only [mapNet,Tri.fmap,scaled,columns,col,Int.cast_sub,gridCast]

theorem samplesReal {m : ℝ} (r : Root m) (t : Pattern) (a b : Int) :
    Tri.fmap (Cub.value m) (invariants t a b) = geometry m t ((a:ℝ)/2) ((b:ℝ)/2) := by
  unfold invariants
  rw [formsReal r,dataReal r,colsCast]
  rfl

theorem sign_transfer {m : ℝ} (r : Root m) (t : Pattern) (ht : t ∈ regularList ++ splitList)
    (d : degreeOK m t) (x y : ℝ) (hx : unit x) (hy : unit y) :
    0 ≤ (geometry m t x y).z ∨ 0 ≤ (geometry m t x y).x ∧ 0 ≤ (geometry m t x y).y :=
  signs_of_nine r t ht _ _ _
    (represents_of_int _ t Tri.x _ d.1 (fun a b => congrArg Tri.x (samplesReal r t a b)))
    (represents_of_int _ t Tri.y _ d.2.1 (fun a b => congrArg Tri.y (samplesReal r t a b)))
    (represents_of_int _ t Tri.z _ d.2.2 (fun a b => congrArg Tri.z (samplesReal r t a b)))
    x y hx hy

#print axioms sign_transfer
end Tetra.Spike
