import PlaneSigns

/-! A rational containment test for two orthonormal frames.
All arithmetic and decisions used by `check` are computable over ℚ. -/
namespace Five.Box7
open Tetra Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

structure RCard where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ
  c : Fin 3 → ℚ
  d : Fin 3 → ℚ
  offset : ℚ × ℚ

def dotQ (a b : Fin 3 → ℚ) : ℚ := a 0*b 0+a 1*b 1+a 2*b 2

def orthoQ (a b : Fin 3 → ℚ) : Prop :=
  dotQ a a = 1 ∧ dotQ b b = 1 ∧ dotQ a b = 0

instance (a b : Fin 3 → ℚ) : Decidable (orthoQ a b) := by
  unfold orthoQ
  infer_instance

def gridQ (n : ℕ) (q : Fin 8 → ℤ) : Vertex → Fin 3 → ℚ :=
  Cells.data (fun i => (q i:ℚ)/n)

def shotQ (a b v : Fin 3 → ℚ) : ℚ × ℚ := (dotQ a v,dotQ b v)

def areaQ (u v : ℚ × ℚ) : ℚ := u.1*v.2-u.2*v.1

def signsQ (P : Vertex → ℚ × ℚ) (x : ℚ × ℚ) : Prop :=
  ∀ i, P i = x ∨ ∃ j, 0 < areaQ (P i-x) (P j-x)

instance (P : Vertex → ℚ × ℚ) (x : ℚ × ℚ) : Decidable (signsQ P x) := by
  unfold signsQ
  infer_instance

def check (v : RCard) (n : ℕ) (q : Fin 8 → ℤ) (r : ℚ) : Prop :=
  orthoQ v.a v.b ∧ orthoQ v.c v.d ∧
    ∀ i, signsQ (fun j => shotQ v.a v.b (gridQ n q j))
      (r • shotQ v.c v.d (gridQ n q i)+v.offset)

instance (v : RCard) (n : ℕ) (q : Fin 8 → ℤ) (r : ℚ) : Decidable (check v n q r) := by
  unfold check
  infer_instance

noncomputable section

def embed (v : Fin 3 → ℚ) : Space := !₂[(v 0:ℝ),(v 1:ℝ),(v 2:ℝ)]
def transQ (v : ℚ × ℚ) : Plane := ((v.1:ℝ),(v.2:ℝ))

lemma dotQ_cast (a b : Fin 3 → ℚ) : (dotQ a b:ℝ) = ⟪embed a,embed b⟫ := by
  rw [embed,embed,Five.triple]
  simp [dotQ]

lemma orthoQ_iff (a b : Fin 3 → ℚ) : orthoQ a b ↔ Ortho2 (embed a) (embed b) := by
  simp only [Ortho2,orthoQ,←dotQ_cast]
  norm_cast

lemma gridQ_cast (n : ℕ) (q : Fin 8 → ℤ) (i : Vertex) :
    embed (gridQ n q i) = Cells.geom (Cells.grid n q) i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [embed,gridQ,Cells.geom,Cells.data,Cells.grid]

lemma shotQ_cast (a b v : Fin 3 → ℚ) :
    transQ (shotQ a b v) = shot (embed a) (embed b) (embed v) := by
  simp only [transQ,shotQ,shot,dotQ_cast]

lemma transQ_affine (p v : ℚ × ℚ) (r : ℚ) :
    transQ (r • p+v) = (r:ℝ) • transQ p+transQ v := by
  ext <;> simp [transQ]

lemma transQ_inj (p v : ℚ × ℚ) : transQ p = transQ v ↔ p = v := by
  simp [transQ,Prod.ext_iff]

lemma areaQ_iff (p q x : ℚ × ℚ) :
    0 < areaQ (p-x) (q-x) ↔ 0 < area (transQ p-transQ x) (transQ q-transQ x) := by
  simp only [areaQ,area,transQ,Prod.fst_sub,Prod.snd_sub]
  norm_cast

lemma signsQ_iff (P : Vertex → ℚ × ℚ) (x : ℚ × ℚ) :
    signsQ P x ↔ signs (fun i => transQ (P i)) (transQ x) := by
  simp only [signsQ,signs,transQ_inj,← areaQ_iff]

theorem check_iff (v : RCard) (n : ℕ) (q : Fin 8 → ℤ) (r : ℚ) :
    check v n q r ↔ (Ortho2 (embed v.a) (embed v.b) ∧
      Ortho2 (embed v.c) (embed v.d) ∧
      ∀ i, signs (fun j => shot (embed v.a) (embed v.b) (Cells.geom (Cells.grid n q) j))
        ((r:ℝ) • shot (embed v.c) (embed v.d) (Cells.geom (Cells.grid n q) i)+transQ v.offset)) := by
  simp only [check,orthoQ_iff,signsQ_iff,transQ_affine,shotQ_cast,gridQ_cast]

#print axioms check_iff
end
end Five.Box7
