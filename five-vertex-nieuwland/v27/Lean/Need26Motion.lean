import Need26Axis
/-! A quantitative cost of adapting to the four samples. Compare the
entries of the two projection frames in the same coordinates. -/
noncomputable section
namespace Five.Need26
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000

def close (δ : ℝ) (A B U V : Space) :=
  ∀ k, |U k-A k| ≤ δ ∧ |V k-B k| ≤ δ

variable {h ε s δ : ℝ} {A B C D U V : Space} {n : Plane}

lemma side_bounds (p : 0<h) (k : h^2≤3/4) (e : 0<ε) (l : ε<1)
    (j : Fin 3) (i m : Vertex) (c : Fin 3) :
    |outer h ε j i c-outer h ε j m c|≤1 := by
  have h1 : h≤1 := by nlinarith
  have a : 0≤(J h ε j).1 ∧ (J h ε j).1≤1 := by
    fin_cases j <;> norm_num [J,equator,middle] <;>
      constructor <;> linarith only [e,l]
  have b : 0≤(J h ε j).2 ∧ (J h ε j).2≤1 := by
    have y := inner p e l.le j
    exact ⟨y.1.le,y.2.1.le.trans h1⟩
  have low := mul_pos e p
  have high := mul_pos (sub_pos.mpr l) p
  let P := outer h ε j
  have box (i : Vertex) : (0≤P i 0 ∧ P i 0≤1) ∧ (0≤P i 1 ∧ P i 1≤1) ∧
      (-ε*h≤P i 2 ∧ P i 2≤(1-ε)*h) := by
    fin_cases i <;> norm_num [P,outer,point,family]
    all_goals split_ands <;> linarith only [a,b,p,h1,low,high]
  change |P i c-P m c|≤1
  have cases : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
  rcases cases with rfl|rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [box i,box m,h1]

lemma axes (u : Center23.unit n) (g : close δ A B U V) (k : Fin 3) :
    |axis U V n k-axis A B n k| ≤ 2*δ := by
  have f : |n.1|≤1 ∧ |n.2|≤1 := by
    unfold Center23.unit at u
    constructor <;> apply le_of_sq_le_sq _ zero_le_one <;> rw [sq_abs] <;>
      linarith only [u,sq_nonneg n.1,sq_nonneg n.2]
  rw [show axis U V n k-axis A B n k=n.1*(U k-A k)+n.2*(V k-B k)
    by simp [axis];ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) f.1).trans (g k).1)
    ((mul_le_of_le_one_left (abs_nonneg _) f.2).trans (g k).2)

lemma cost {P : Solid} (i j : Vertex) (u : Center23.unit n) (g : close δ A B U V)
    (side : ∀ k, |P i k-P j k|≤1) :
    ⟪axis U V n,P i⟫-⟪axis U V n,P j⟫ ≤
      ⟪axis A B n,P i⟫-⟪axis A B n,P j⟫ + 6*δ := by
  have b (k : Fin 3) :
      (axis U V n k-axis A B n k)*(P i k-P j k)≤2*δ := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (side k)).trans (axes u g k)
  rw [Shadow9.dot,Shadow9.dot,Shadow9.dot,Shadow9.dot]
  linarith only [b 0,b 1,b 2]

lemma flip (g : close δ A B U V) : close δ U V A B := by
  intro k
  rw [abs_sub_comm,abs_sub_comm (B k)]
  exact g k

def tracks (h ε s δ : ℝ) (A B C D : Space) :=
  ∀ i, ∃ A' B' C' D' : Space, close δ A B A' B' ∧ close δ C D C' D' ∧
    fits (outer h ε i) A' B' C' D' s

theorem price (p : 0<h) (k : h^2≤3/4) (e : 0<ε) (l : ε<1)
    (big : 1<s) (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : fits (center h) A B C D s) (track : tracks h ε s δ A B C D) :
    h*(s*(1-ε)-1) ≤ 6*δ*(1+s) := by
  have ps := zero_lt_one.trans big
  obtain ⟨n,w,y⟩ := Center23.perp (A 0) (B 0)
  let u := axis A B n
  let v := axis C D n
  have z : u 0=0 := by simpa [u,axis] using y
  have unit : |u 1|^2 + |u 2|^2 = 1 := by
    have a : ⟪u,u⟫=1 := Center23.normal ab w
    rw [Shadow9.dot,z] at a
    rw [sq_abs,sq_abs];linarith only [a]
  have other : flat v^2+|v 2|^2=1 := by
    have a : ⟪v,v⟫=1 := Center23.normal cd w
    rw [Shadow9.dot] at a
    rw [flat,Real.sq_sqrt (by positivity),sq_abs];linarith only [a]
  have high : 0<max |u 1| |u 2| := by
    by_contra! bad
    rw [max_le_iff] at bad
    rw [le_antisymm bad.1 (abs_nonneg _),le_antisymm bad.2 (abs_nonneg _)] at unit
    norm_num at unit
  have f : 0≤flat v := by unfold flat;positivity
  have ml : max (flat v) |v 2| < max |u 1| |u 2| := by
    obtain ⟨i,j,low⟩ := center_moving p k v
    have g0 := (mul_le_mul_of_nonneg_left low ps.le).trans (test g n (center_host p z) i j)
    by_contra! q
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q p.le) ps.le
    linarith only [t,g0,mul_lt_mul_of_pos_right big (mul_pos p high)]
  have sl : |u 1| + |u 2| ≤ flat v + |v 2| := by
    by_contra! bad
    exact conflict f (abs_nonneg _) (other.trans unit.symm) ml bad
  have one : 1≤flat v + |v 2| := by
    apply le_of_sq_le_sq _ (add_nonneg f (abs_nonneg _))
    linarith only [other,mul_nonneg f (abs_nonneg (v 2))]
  obtain ⟨i,j,b,low⟩ := outer_moving p k e l v
  obtain ⟨A',B',C',D',d1,d2,yes⟩ := track i
  have cut (i0 j0 : Vertex) : ⟪axis A' B' n,outer h ε i i0⟫-⟪axis A' B' n,outer h ε i j0⟫ ≤
      h*(|u 1|+|u 2|)+6*δ :=
    (cost i0 j0 w d1 (side_bounds p k e l i i0 j0)).trans
      (add_le_add_left (outer_host p e l z i i0 j0) _)
  have ll := low.trans (cost j b w (flip d2) (side_bounds p k e l i j b))
  have bound : h*(s*(1-ε)-1)*(flat v + |v 2|) ≤ 6*δ*(1+s) := by
    linarith only [mul_le_mul_of_nonneg_left ll ps.le,test yes n cut j b,
      mul_le_mul_of_nonneg_left sl p.le]
  rcases le_total (h*(s*(1-ε)-1)) 0 with t|t
  · exact t.trans (by have d := (abs_nonneg _).trans (d1 0).1;positivity)
  exact (le_mul_of_one_le_right t one).trans bound

theorem change (big : 1.0072≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D) (g : fits (center (433/500)) A B C D s) :
    ¬tracks (433/500) (1/256) s (1/5000) A B C D := by
  intro f
  have j := price (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) ab cd g f
  linarith only [big,j]

#print axioms cost
#print axioms price
#print axioms change
end Five.Need26
