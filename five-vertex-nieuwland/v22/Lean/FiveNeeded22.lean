import Pentagon22
/-! Every vertex of the pentagonal host is necessary, even if
the translation can be changed after removing a vertex. -/
noncomputable section
namespace Five.Pentagon22
open Tetra FourVertex Real Tetra.Expansion Triple22
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 29000

def reduced (k : Vertex) := convexHull ℝ (H '' {i | i≠k})
def n : Vertex → Plane := ![(82,87),(-11,-21),(139,83),(-3,2),(-1,2)]
def left : Vertex → Vertex := ![0,2,0,1,1]
def right : Vertex → Vertex := ![3,0,3,2,2]
def hi : Vertex → ℝ := ![34136/340,0,42160/340,0,602/340]
def lo : Vertex → ℝ := ![23426/340,-5848/340,0,-1054/340,0]

theorem smaller (k i : Vertex) (h : i≠k) :
    lo k ≤ pay (n k) (H i) ∧ pay (n k) (H i)≤hi k := by
  fin_cases k <;> fin_cases i <;> first | exact False.elim (h rfl) | norm_num [lo,hi,n,H,pay]

theorem spread (k : Vertex) :
    0≤hi k-lo k ∧ hi k-lo k < pay (n k) (V (right k))-pay (n k) (V (left k)) := by
  fin_cases k <;> norm_num [lo,hi,n,V,pay,right,left]

theorem loss (k : Vertex) (s : ℝ) (g : fit (reduced k) V s) : s<1 := by
  obtain ⟨t,z⟩ := g
  have b := bound (G:=H '' {i | i≠k}) (n:=n k) (M:=hi k)
    (by rintro _ ⟨i,h,rfl⟩;exact (smaller k i h).2) (z (right k))
  have a := bound (G:=H '' {i | i≠k}) (n:=-(n k)) (M:=-lo k)
    (by
      rintro _ ⟨i,h,rfl⟩
      have e : pay (-n k) (H i)= -pay (n k) (H i) := by simp [pay];ring
      rw [e];exact neg_le_neg (smaller k i h).1) (z (left k))
  by_contra! w
  obtain ⟨l,r⟩ := spread k
  have m := mul_le_mul_of_nonneg_right w (l.trans r.le)
  simp only [pay,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b m r
  linarith only [a,b,m,r]

theorem exposed (k : Vertex) : H k ∉ reduced k := by
  intro mem
  have sub : K ⊆ reduced k := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i,rfl⟩
    by_cases h : i=k
    · rw [h];exact mem
    exact subset_convexHull ℝ _ ⟨i,h,rfl⟩
  have h := loss k best ⟨shift,fun i => sub (optimal.1 i)⟩
  norm_num [best] at h

theorem all_five :
    IsGreatest {s | fit K V s} (2067/1915) ∧
    (∀ k : Vertex, ∀ s, fit (reduced k) V s → s<1) ∧
    2067/1915 ≤ number (hull P) :=
  ⟨⟨⟨shift,optimal.1⟩,fun _ => upper⟩,loss,achieved⟩
#print axioms all_five
#print axioms exposed
end Five.Pentagon22
