import Box23
/-! Rectangular meshes for the crossing and split variables. A new
frame, pole fraction and four or five segment offsets can be selected
separately for each part. Shared boundaries are included. -/
noncomputable section
namespace Five.Mesh23
open Tetra FourVertex Real Segment23 Opening23 Box23
open Grid16 (unit point)
open Bulk20 (Box contains)
open Chord15 (Cross)
open Oblique14 (family)
set_option maxHeartbeats 3800000
set_option maxRecDepth 27000

def portion {n : ℕ} (i : Fin n) : Span :=
  ⟨(2*(i.val:ℝ)+1)/(2*n),1/(2*(n:ℝ))⟩

lemma range {n : ℕ} (i : Fin n) {z : ℝ} :
    (portion i).edge z ↔ z=(i.val:ℝ)/n ∨ z=((i.val:ℝ)+1)/n := by
  have p : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [Span.edge,portion,Bulk20.atEnd]
  rw [←sub_div,←add_div]
  rw [show (2*(i.val:ℝ)+1-1)/(2*n)=(i.val:ℝ)/n by field_simp;ring,
    show (2*(i.val:ℝ)+1+1)/(2*n)=((i.val:ℝ)+1)/n by field_simp;ring]

lemma bounded {n : ℕ} (i : Fin n) (z : ℝ) (e : (portion i).edge z) : unit z := by
  have p : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have b : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
  rcases (range i).mp e with rfl|rfl
  · exact ⟨by positivity,(div_le_one p).mpr (by linarith)⟩
  exact ⟨by positivity,(div_le_one p).mpr b⟩

lemma cover {n : ℕ} (pn : 0<n) {z : ℝ} (k : unit z) : ∃ i : Fin n, (portion i).mem z := by
  have p : 0<(n:ℝ) := by exact_mod_cast pn
  obtain ⟨i,a,b⟩ := Grid16.pick n pn (z*n) (mul_nonneg k.1 p.le)
    (by simpa using mul_le_mul_of_nonneg_right k.2 p.le)
  refine ⟨i,?_⟩
  simp only [Span.mem,portion,abs_le]
  constructor <;> field_simp <;> linarith only [a,b]

def wins (b : Box) :=
  ∃ m n : ℕ, 0<m ∧ 0<n ∧ ∀ (i : Fin m) (j k : Fin n),
    ∃ c, certify c b (portion i) (portion j) (portion k)

def strip (b : Box) :=
  ∃ n : ℕ, 0<n ∧ ∀ (j k : Fin n), ∃ c : Cut, c.cam.X=0 ∧
    ∀ β r, (portion j).edge β → (portion k).edge r → active c b 0 β r

theorem include_strip {b : Box} (h : strip b) : wins b := by
  obtain ⟨n,p,g⟩ := h
  refine ⟨1,n,by decide,p,?_⟩
  intro i j k
  obtain ⟨c,z,t⟩ := g j k
  refine ⟨c,?_⟩
  intro α β r _ y w _ A H D E T u v e f x l m q
  rw [Cost23.free c l m q A H D E T α β r z]
  exact t β r y w A H D E T u v e f x l m q

variable {a h d e t x y u p q v α β r : ℝ} {b : Box}
theorem all_points (w : wins b) (loc : contains b a h d e t)
    (ph : 0<h) (j : unit α) (k : unit β) (l : unit r) :
    Witness (point a h d e t α β r) Grid16.trial := by
  obtain ⟨m,n,pm,pn,g⟩ := w
  obtain ⟨i,x⟩ := cover pm j
  obtain ⟨j,y⟩ := cover pn k
  obtain ⟨k,z⟩ := cover pn l
  obtain ⟨c,e⟩ := g i j k
  exact placement loc ph x y z (bounded j) e

theorem witness (w : wins b) (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) :
    Witness (family a h x y u p q v) Grid16.trial := by
  obtain ⟨α,β,r,j,k,l,f,e⟩ := Grid16.product m
  rw [←e];exact all_points w loc m.ph j k ⟨l.le,f.le⟩

theorem lower (w : wins b) (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) :=
  Five.lower (Oblique14.full m.ph m.pu) Grid16.tpos (witness w m loc)
#print axioms include_strip
#print axioms all_points
#print axioms lower
end Five.Mesh23
