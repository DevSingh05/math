import RatGrid

/-! Interval arithmetic on integer coordinate blocks. -/
namespace Five.Box7.Pack
set_option maxHeartbeats 2500000

abbrev Node := Fin 8 → ℤ
structure Box where
  lo : Node
  hi : Node
def InBox (q : Node) (B : Box) : Prop := ∀ i, B.lo i ≤ q i ∧ q i ≤ B.hi i
structure Span where
  lo : ℚ
  hi : ℚ
def Has (I : Span) (x : ℚ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def con (x : ℚ) : Span := ⟨x,x⟩
def plus (a b : Span) : Span := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Span) : Span := ⟨a.lo-b.hi,a.hi-b.lo⟩
def times (a b : Span) : Span :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
theorem constant (x : ℚ) : Has (con x) x := ⟨le_rfl,le_rfl⟩
variable {a b : Span} {x y : ℚ}
theorem Has.plus (h : Has a x) (g : Has b y) : Has (plus a b) (x+y) :=
  ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩
theorem Has.minus (h : Has a x) (g : Has b y) : Has (minus a b) (x-y) :=
  ⟨sub_le_sub h.1 g.2,sub_le_sub h.2 g.1⟩
theorem Has.times (h : Has a x) (g : Has b y) : Has (times a b) (x*y) := by
  have step (r : ℚ) : min (r*b.lo) (r*b.hi) ≤ r*y ∧ r*y ≤ max (r*b.lo) (r*b.hi) := by
    rcases le_total 0 r with p|p
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left g.1 p),
        le_max_of_le_right (mul_le_mul_of_nonneg_left g.2 p)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left g.2 p),
        le_max_of_le_left (mul_le_mul_of_nonpos_left g.1 p)⟩
  rcases le_total 0 y with p|p
  · exact ⟨min_le_of_left_le ((step a.lo).1.trans (mul_le_mul_of_nonneg_right h.1 p)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 p).trans (step a.hi).2)⟩
  · exact ⟨min_le_of_right_le ((step a.hi).1.trans (mul_le_mul_of_nonpos_right h.2 p)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 p).trans (step a.lo).2)⟩

def point (n : ℕ) (B : Box) (i : Vertex) (k : Fin 3) : Span :=
  ⟨gridQ n B.lo i k, gridQ n B.hi i k⟩

theorem point_has (n : ℕ) {q : Node} {B : Box} (h : InBox q B) (i : Vertex) (k : Fin 3) :
    Has (point n B i k) (gridQ n q i k) := by
  have r (j : Fin 8) : (B.lo j:ℚ)/n ≤ q j / (n:ℚ) ∧
      (q j:ℚ)/n ≤ B.hi j / (n:ℚ) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast (h j).1) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast (h j).2) (by positivity)⟩
  fin_cases i <;> fin_cases k <;> norm_num [Has,point,gridQ,Cells.data] <;> exact r _
end Five.Box7.Pack
