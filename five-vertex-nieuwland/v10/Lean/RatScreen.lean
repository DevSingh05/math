import GridCriterion
namespace Five.Box7
set_option maxHeartbeats 2200000

def inputs (n : ℕ) : Finset (Fin 8 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 8 => Finset.Icc (-(n:ℤ)) (n:ℤ))

theorem mem_inputs (n : ℕ) (q : Fin 8 → ℤ) :
    q ∈ inputs n ↔ ∀ i, |q i| ≤ (n:ℤ) := by
  simp only [inputs,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

private def rationalNode (n : ℕ) (q : Fin 8 → ℤ) (i : Fin 8) : ℚ := (q i:ℚ) / n
private def point (n : ℕ) (q : Fin 8 → ℤ) : Vertex → Fin 3 → ℚ :=
  Cells.data (rationalNode n q)
private def len2 (n : ℕ) (q : Fin 8 → ℤ) (i j : Vertex) : ℚ :=
  ∑ k, (point n q i k - point n q j k)^2

/-- A rational screen with the Euclidean diameter test performed in squares. -/
def screenQ (n : ℕ) (q : Fin 8 → ℤ) : Prop :=
  (1:ℚ)/260 ≤ rationalNode n q 1 + 87/100*(1/n) ∧
  (∃ i, (1:ℚ)/530 ≤ |point n q i 2| + 87/100*(1/n)) ∧
  ∀ i j : Vertex, len2 n q i j ≤ (1+174/100*(1/(n:ℚ)))^2

instance (n : ℕ) (q : Fin 8 → ℤ) : Decidable (screenQ n q) := by
  unfold screenQ
  infer_instance

private lemma realNode (n : ℕ) (q : Fin 8 → ℤ) (i : Fin 8) :
    (rationalNode n q i:ℝ) = Cells.grid n q i := by
  unfold rationalNode Cells.grid
  push_cast
  rfl

private lemma realPoint (n : ℕ) (q : Fin 8 → ℤ) (i : Vertex) (k : Fin 3) :
    (point n q i k : ℝ) = Cells.ix (Cells.grid n q) k i := by
  fin_cases i <;> fin_cases k <;> norm_num [point,Cells.ix,Cells.data,realNode]

private lemma realLen (n : ℕ) (q : Fin 8 → ℤ) (i j : Vertex) :
    (len2 n q i j:ℝ) =
      dist (Cells.geom (Cells.grid n q) i) (Cells.geom (Cells.grid n q) j)^2 := by
  simp only [len2,Rat.cast_sum,Rat.cast_pow,Rat.cast_sub,realPoint,
    EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  rfl

theorem screenQ_iff (n : ℕ) (q : Fin 8 → ℤ) :
    screenQ n q ↔ screen (Cells.grid n q) (1/(n:ℝ)) := by
  unfold screenQ screen
  refine and_congr ?_ (and_congr (exists_congr fun i => ?_)
    (forall_congr' fun i => forall_congr' fun j => ?_))
  · rw [← Rat.cast_le (K:=ℝ)]
    norm_num [realNode]
  · rw [← Rat.cast_le (K:=ℝ)]
    norm_num [realPoint]
  · rw [← Rat.cast_le (K:=ℝ),realLen,
      ←sq_le_sq₀ dist_nonneg (by positivity : (0:ℝ) ≤ 1+1.74*(1/(n:ℝ)))]
    norm_num
#print axioms screenQ_iff
#print axioms mem_inputs
end Five.Box7
