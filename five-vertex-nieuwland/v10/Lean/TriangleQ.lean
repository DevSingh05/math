import TriangleSupport
/-! Block tests for a projected triangular opening. The translation
can vary from node to node, while the two frames are kept fixed. -/
namespace Five.Support8
open Tetra Box7.Pack Cells
open Box7 (RCard orthoQ gridQ shotQ transQ embed shotQ_cast gridQ_cast orthoQ_iff transQ_affine)
set_option maxHeartbeats 2800000
set_option maxRecDepth 19000

def floor5 (u : Vertex → ℚ) := min (min (min (min (u 0) (u 1)) (u 2)) (u 3)) (u 4)
lemma floor5_le (u : Vertex → ℚ) (i) : floor5 u ≤ u i := by
  fin_cases i <;> simp [floor5,min_le_iff]

def low (a b c : Tile) := (areaSpan (diff b a) (diff c a)).lo
def reserve (a b : Tile) (y : Vertex → Tile) := floor5 (fun i => low a b (y i))
def budget (a b c : Tile) (y : Vertex → Tile) :=
  reserve b c y + reserve c a y + reserve a b y

structure Pose where
  v : RCard
  i : Vertex
  j : Vertex
  k : Vertex

def H (n : ℕ) (B : Box) (v : RCard) (i : Vertex) := ray v.a v.b (point n B i)
def Y (n : ℕ) (B : Box) (r : ℚ) (v : RCard) (i : Vertex) :=
  move r (0,0) (ray v.c v.d (point n B i))

def ok (n : ℕ) (B : Box) (r : ℚ) (f : Pose) : Prop :=
  let v := f.v
  let Z := H n B v
  orthoQ v.a v.b ∧ orthoQ v.c v.d ∧ 0 < low (Z f.i) (Z f.j) (Z f.k) ∧
    0 ≤ budget (Z f.i) (Z f.j) (Z f.k) (Y n B r v)
instance (n B r f) : Decidable (ok n B r f) := by unfold ok;dsimp only;infer_instance

lemma low_le {a b c : Tile} {x y z : ℚ × ℚ} (u : hit a x) (v : hit b y) (w : hit c z) :
    (low a b c:ℝ) ≤ area (transQ x) (transQ y) (transQ z) := by
  have h := Rat.cast_le (K:=ℝ) |>.mpr (((v.diff u).area (w.diff u)).1)
  simpa only [low,Box7.areaQ,area,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub,Rat.cast_mul,transQ] using h

lemma reserve_le {a b : Tile} {x y : ℚ × ℚ} {t : Vertex → Tile} {z : Vertex → ℚ × ℚ}
    (u : hit a x) (v : hit b y) (w : ∀ i, hit (t i) (z i)) (i) :
    (reserve a b t:ℝ) ≤ area (transQ x) (transQ y) (transQ (z i)) :=
  (Rat.cast_le.mpr (floor5_le (fun i => low a b (t i)) i)).trans (low_le u v (w i))

theorem sound {n : ℕ} {B : Box} {r : ℚ} {q : Node} {f : Pose}
    (h : InBox q B) (m : ok n B r f) :
    Witness (geom (grid n q)) (r:ℝ) := by
  obtain ⟨v,i,j,k⟩ := f
  obtain ⟨a,b,p,slack⟩ := m
  let Z := fun i => shotQ v.a v.b (gridQ n q i)
  let V := fun i => r • shotQ v.c v.d (gridQ n q i) + ((0,0):ℚ × ℚ)
  have u (i : Vertex) : hit (H n B v i) (Z i) := shot_hit h n i _ _
  have t (i : Vertex) : hit (Y n B r v i) (V i) := (shot_hit h n i v.c v.d).move r _
  have host (i : Vertex) : transQ (Z i) ∈ panel (geom (grid n q)) (embed v.a) (embed v.b) := by
    unfold Z
    rw [shotQ_cast,gridQ_cast]
    exact corner i
  have pl (i : Vertex) : transQ (V i) = (r:ℝ) • shot (embed v.c) (embed v.d) (geom (grid n q) i) := by
    unfold V
    rw [transQ_affine,shotQ_cast,gridQ_cast]
    simp [transQ]
  refine give ((orthoQ_iff _ _).mp a) ((orthoQ_iff _ _).mp b)
    (host i) (host j) (host k) (lt_of_lt_of_le (Rat.cast_pos.mpr p) (low_le (u i) (u j) (u k))) ?_
  intro x y z
  dsimp only
  rw [←pl,←pl,←pl]
  have e : (0:ℝ) ≤ (budget (H n B v i) (H n B v j) (H n B v k) (Y n B r v):ℝ) :=
    Rat.cast_nonneg.mpr slack
  rw [budget,Rat.cast_add,Rat.cast_add] at e
  exact e.trans (add_le_add (add_le_add (reserve_le (u j) (u k) t x)
    (reserve_le (u k) (u i) t y)) (reserve_le (u i) (u j) t z))
#print axioms sound
end Five.Support8
