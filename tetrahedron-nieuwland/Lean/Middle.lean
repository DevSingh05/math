import Labels
import Strong
noncomputable section
namespace Tetra

theorem six {e : Edges} (rd : RegularData e) (u : Row) :
    energy e u = -(u 0*u 1*e 0 1 + u 0*u 2*e 0 2 + u 0*u 3*e 0 3 +
      u 1*u 2*e 1 2 + u 1*u 3*e 1 3 + u 2*u 3*e 2 3) := by
  simp only [energy,Fin.sum_univ_four,rd.1,rd.2 1 0,rd.2 2 0,rd.2 3 0,
    rd.2 2 1,rd.2 3 1,rd.2 3 2]
  ring

def e₀ : Row := ![1,0,0,0]
def e₁ : Row := ![0,1,0,0]
def e₂ : Row := ![0,0,1,0]
def e₃ : Row := ![0,0,0,1]

def midMap (adj : Bool) (choice : Strong.Choice) : I → Row :=
  let L := if choice.2 then e₀ else e₁
  let R := if choice.2 then e₁ else e₀
  let top := if choice.1 then e₂ else e₃
  if adj then ![L,top,R,top] else ![top,top,L,R]
def dirP (adj : Bool) : Row :=
  if adj then ![-1,0,1,0] else ![0,0,-1,1]
def dirQ (adj : Bool) : Row :=
  if adj then ![-1/2,1/2,-1/2,1/2] else ![1/2,1/2,-1/2,-1/2]

theorem bary_mid (adj : Bool) (o : Strong.Choice) : ∀ i, Bary (midMap adj o i) := by
  have b0 : Bary e₀ := by
    constructor
    · intro j; fin_cases j <;> norm_num [e₀]
    · norm_num [Fin.sum_univ_four,e₀]
  have b1 : Bary e₁ := by
    constructor
    · intro j; fin_cases j <;> norm_num [e₁]
    · norm_num [Fin.sum_univ_four,e₁]
  have b2 : Bary e₂ := by
    constructor
    · intro j; fin_cases j <;> norm_num [e₂]
    · norm_num [Fin.sum_univ_four,e₂]
  have b3 : Bary e₃ := by
    constructor
    · intro j; fin_cases j <;> norm_num [e₃]
    · norm_num [Fin.sum_univ_four,e₃]
  intro i
  rcases o with ⟨x,y⟩
  cases adj <;> cases x <;> cases y <;> fin_cases i <;> assumption

def band (e : Edges) (adj : Bool) : Strong.Four ℝ :=
  ⟨200-200*(if adj then e 0 3 else e 0 2),
   200-200*(if adj then e 1 2 else e 0 3),
   200-200*(if adj then e 1 3 else e 1 2),
   200-200*e 2 3⟩

def params (e : Edges) (adj : Bool) : Strong.Four ℝ :=
  if adj then band e true else
    ⟨200-200*e 0 2,200-200*e 0 3,200-200*e 1 2,200-200*e 1 3⟩

def baseEdge (e : Edges) (adj : Bool) := if adj then e 0 2 else e 2 3

def blend (adj : Bool) (x y : ℝ) : Row := fun i => x * dirP adj i + y * dirQ adj i

set_option maxHeartbeats 4000000
theorem source_mid (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (adj : Bool) (x y : ℝ) :
    Strong.source adj (200-200*baseEdge e adj) (params e adj) x y =
    200*energy e (blend adj x y) := by
  rw [six rd,ab]
  cases adj <;> simp [baseEdge,params,band,Strong.source,Strong.energy,Strong.before,
    blend,dirP,dirQ] <;> ring

theorem target_mid (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (adj : Bool) (o : Strong.Choice) (x y : ℝ) :
    Strong.target adj o (200-200*baseEdge e adj) (params e adj) x y =
    200*energy e (push (midMap adj o) (blend adj x y)) := by
  rw [six rd,ab]
  rcases o with ⟨a,b⟩
  cases adj <;> cases a <;> cases b <;>
    simp [baseEdge,params,band,Strong.target,Strong.energy,Strong.after,blend,
      dirP,dirQ,push,midMap,e₀,e₁,e₂,e₃,Fin.sum_univ_four] <;> ring

theorem middle (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (t : ℝ) (range : 7 ≤ 200-200*t ∧ 200-200*t ≤ 36)
    (lo : ∀ i j, i ≠ j → t ≤ e i j ∧ e i j ≤ 1)
    (short : e 0 2 = t ∨ e 2 3 = t) : Expands e (103/100) := by
  obtain ⟨adj,he⟩ : ∃ adj : Bool, baseEdge e adj = t := by
    rcases short with k|k
    · exact ⟨true,k⟩
    · exact ⟨false,k⟩
  let g := params e adj
  have h : ∀ i j, i ≠ j → 0 ≤ 200-200*e i j ∧ 200-200*e i j ≤ 200-200*t := by
    intro i j hij
    obtain ⟨l,r⟩ := lo i j hij
    constructor <;> linarith
  have h0 := h 0 2 (by decide)
  have h1 := h 0 3 (by decide)
  have h2 := h 1 2 (by decide)
  have h3 := h 1 3 (by decide)
  have h4 := h 2 3 (by decide)
  have all : (0 ≤ g.a ∧ g.a ≤ 200-200*t) ∧ (0 ≤ g.b ∧ g.b ≤ 200-200*t) ∧
      (0 ≤ g.c ∧ g.c ≤ 200-200*t) ∧ (0 ≤ g.d ∧ g.d ≤ 200-200*t) := by
    unfold g
    cases adj
    · exact ⟨h0,h1,h2,h3⟩
    · exact ⟨h1,h2,h3,h4⟩
  obtain ⟨a,b,c,d⟩ := all
  obtain ⟨o,ok⟩ := Strong.expansion _ g.a g.b g.c g.d adj range.1 range.2
    a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
  refine ⟨midMap adj o, dirP adj,dirQ adj,bary_mid adj o,?_,?_,?_⟩
  · cases adj <;> norm_num [dirP,Fin.sum_univ_four]
  · cases adj <;> norm_num [dirQ,Fin.sum_univ_four]
  · intro x y nz
    have k := ok x y nz
    change _ * Strong.source adj _ (params e adj) x y <
      Strong.target adj o _ (params e adj) x y at k
    rw [← he,source_mid e rd ab,target_mid e rd ab] at k
    change 103/100 * energy e (blend adj x y) <
      energy e (push (midMap adj o) (blend adj x y))
    linarith only [k]
end Tetra
