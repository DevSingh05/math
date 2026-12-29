import RollGeometry
/-! A rational certificate for the exact squared enlargement in a fixed
plane, optimized over every roll and translation in a triangular opening. -/
namespace Five.Roll11
set_option maxHeartbeats 4700000
set_option maxRecDepth 32000
abbrev RFan := Edge → Vertex → ℚ × ℚ
def best (f : Vertex → ℚ) : ℚ :=
  max (max (max (max (f 0) (f 1)) (f 2)) (f 3)) (f 4)
def side (F : RFan) (x y : ℚ) (e : Edge) (i : Vertex) :=
  (F e i).1*x + (F e i).2*y
def width (F : RFan) (x y : ℚ) := best (side F x y 0)+best (side F x y 1)+best (side F x y 2)
def dx (F : RFan) (e : Edge) (i j : Vertex) := (F e i).2-(F e j).2
def dy (F : RFan) (e : Edge) (i j : Vertex) := (F e j).1-(F e i).1

def upper (F : RFan) (h c : ℚ) : Prop :=
  ∀ e i j, let x := dx F e i j; let y := dy F e i j
           0 < x^2+y^2 → 0 < width F x y ∧ h^2*(x^2+y^2) ≤ c*(width F x y)^2
def touch (F : RFan) (h c : ℚ) (e : Edge) (i j : Vertex) : Prop :=
  let x := dx F e i j
  let y := dy F e i j
  0 < x^2+y^2 ∧ c*(width F x y)^2 = h^2*(x^2+y^2)
instance (F h c) : Decidable (upper F h c) := by unfold upper;dsimp only;infer_instance
instance (F h c e i j) : Decidable (touch F h c e i j) := by unfold touch;dsimp only;infer_instance

noncomputable section
def lift (F : RFan) : Fan := fun e i => ((F e i).1,(F e i).2)
lemma attained (f : Vertex → ℚ) : ∃ i, f i=best f := by
  apply (show best f = f 0 ∨ best f = f 1 ∨ best f = f 2 ∨ best f = f 3 ∨ best f = f 4 →
      ∃ i, f i=best f from by
    rintro (z|z|z|z|z)
    · exact ⟨0,z.symm⟩
    · exact ⟨1,z.symm⟩
    · exact ⟨2,z.symm⟩
    · exact ⟨3,z.symm⟩
    · exact ⟨4,z.symm⟩)
  unfold best
  simp only [max_def]
  split_ifs <;> simp

lemma edge_bound (f : Vertex → ℚ) (i : Vertex) : f i ≤ best f := by
  fin_cases i <;> simp [best,le_max_iff]

lemma bill (F : RFan) (x y : ℚ) (i j k : Vertex) :
    charge (lift F) x y i j k =
    ((side F x y 0 i + side F x y 1 j + side F x y 2 k:ℚ):ℝ) := by
  simp [charge,lift,run,side]

variable {F : RFan} {h c : ℚ} {s : ℝ}
theorem at_most (ps : 0 < s)
    (m : finiteTest (lift F) ((h:ℝ)/s)) (v : upper F h c) : s^2 ≤ (c:ℝ) := by
  obtain ⟨e,i,j,k⟩ := m
  let x := dx F e i j
  let y := dy F e i j
  have k' : ray (lift F) ((h:ℝ)/s) x y := by simpa [x,y,dx,dy,lift] using k
  have t : 0 < x^2+y^2 := by exact_mod_cast k'.1
  obtain ⟨p,r⟩ := v e i j t
  obtain ⟨a,ea⟩ := attained (side F x y 0)
  obtain ⟨b,eb⟩ := attained (side F x y 1)
  obtain ⟨d,ed⟩ := attained (side F x y 2)
  have l := k'.2 a b d
  rw [bill,ea,eb,ed] at l
  have z : 0 < (width F x y:ℝ) := Rat.cast_pos.mpr p
  have g := l.resolve_left z.not_ge
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at g
  have rr : (h:ℝ)^2*((x:ℝ)^2+(y:ℝ)^2) ≤ (c:ℝ)*(width F x y:ℝ)^2 := by exact_mod_cast r
  exact le_of_mul_le_mul_right (by rw [mul_comm];exact g.trans rr) (sq_pos_of_pos z)

theorem at_least {e : Edge} {i j : Vertex} (ps : 0 < s)
    (v : touch F h c e i j) (l : s^2 ≤ (c:ℝ)) :
    finiteTest (lift F) ((h:ℝ)/s) := by
  let x := dx F e i j
  let y := dy F e i j
  suffices m : ray (lift F) ((h:ℝ)/s) x y by
    exact ⟨e,i,j,by simpa [x,y,dx,dy,lift] using m⟩
  have positive : 0 < x^2+y^2 := v.1
  have eq : (c:ℝ)*(width F x y:ℝ)^2 = (h:ℝ)^2*((x:ℝ)^2+(y:ℝ)^2) := by
    exact_mod_cast (show c*(width F x y)^2=h^2*(x^2+y^2) from v.2)
  refine ⟨by exact_mod_cast positive,?_⟩
  intro a b d
  rw [bill]
  have g := add_le_add (add_le_add (edge_bound (side F x y 0) a)
      (edge_bound (side F x y 1) b)) (edge_bound (side F x y 2) d)
  have rr := (Rat.cast_le (K:=ℝ)).mpr g
  rcases le_or_gt (0:ℝ) ((side F x y 0 a + side F x y 1 b + side F x y 2 d:ℚ):ℝ) with t|t
  · right
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),←eq,mul_comm]
    exact mul_le_mul l (pow_le_pow_left₀ t rr 2) (sq_nonneg _) ((sq_nonneg s).trans l)
  exact Or.inl t.le
#print axioms at_most
#print axioms at_least
end
end Five.Roll11
