import PackRange
namespace Five.Box7.Pack
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
abbrev Tile := Span × Span
def hit (u : Tile) (x : ℚ × ℚ) := Has u.1 x.1 ∧ Has u.2 x.2
def diff (u v : Tile) : Tile := (minus u.1 v.1,minus u.2 v.2)
def move (r : ℚ) (t : ℚ × ℚ) (u : Tile) : Tile :=
  (plus (times (con r) u.1) (con t.1),plus (times (con r) u.2) (con t.2))
def areaSpan (u v : Tile) : Span := minus (times u.1 v.2) (times u.2 v.1)
def line (a : Fin 3 → ℚ) (X : Fin 3 → Span) : Span :=
  plus (plus (times (con (a 0)) (X 0)) (times (con (a 1)) (X 1)))
    (times (con (a 2)) (X 2))
def ray (a b : Fin 3 → ℚ) (X : Fin 3 → Span) : Tile := (line a X,line b X)
variable {u v : Tile} {x y : ℚ × ℚ}
lemma hit.diff (h : hit u x) (k : hit v y) : hit (diff u v) (x-y) :=
  ⟨h.1.minus k.1,h.2.minus k.2⟩
lemma hit.move (h : hit u x) (r : ℚ) (t : ℚ × ℚ) : hit (move r t u) (r • x+t) :=
  ⟨((constant r).times h.1).plus (constant t.1),((constant r).times h.2).plus (constant t.2)⟩
lemma hit.area (h : hit u x) (k : hit v y) : Has (areaSpan u v) (areaQ x y) :=
  (h.1.times k.2).minus (h.2.times k.1)
lemma shot_hit {q : Node} {B : Box} (h : InBox q B) (n : ℕ) (i : Vertex)
    (a b : Fin 3 → ℚ) : hit (ray a b (point n B i)) (shotQ a b (gridQ n q i)) := by
  have L (s : Fin 3 → ℚ) : Has (line s (point n B i)) (dotQ s (gridQ n q i)) :=
    (((constant (s 0)).times (point_has n h i 0)).plus
      ((constant (s 1)).times (point_has n h i 1))).plus
      ((constant (s 2)).times (point_has n h i 2))
  exact ⟨L a,L b⟩
def gap (n : ℕ) (B : Box) (r : ℚ) (c : RCard) (i j : Vertex) :=
  diff (ray c.a c.b (point n B j)) (move r c.offset (ray c.c c.d (point n B i)))

def fit (n : ℕ) (B : Box) (r : ℚ) (c : RCard) : Prop :=
  orthoQ c.a c.b ∧ orthoQ c.c c.d ∧
    ∀ i j, ∃ k, 0 < (areaSpan (gap n B r c i j) (gap n B r c i k)).lo
instance (n B r c) : Decidable (fit n B r c) := by unfold fit; infer_instance

theorem fit_sound {n : ℕ} {B : Box} {q : Node} {r : ℚ} {c : RCard}
    (h : InBox q B) (k : fit n B r c) : check c n q r := by
  refine ⟨k.1,k.2.1,?_⟩
  intro i j
  obtain ⟨l,t⟩ := k.2.2 i j
  have u := (shot_hit h n i c.c c.d).move r c.offset
  exact .inr ⟨l,t.trans_le (((shot_hit h n j c.a c.b).diff u).area
    ((shot_hit h n l c.a c.b).diff u)).1⟩
#print axioms fit_sound
end Five.Box7.Pack
