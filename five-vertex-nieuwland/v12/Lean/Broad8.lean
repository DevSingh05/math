import Sector8

/-! Choosing the highest vertex of the shadow provides a single proof
for a continuum of boxes, even when the highest index changes. -/
noncomputable section
namespace Five.Broad8
open Tetra FourVertex Meter Cells EndView Sector8
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {x : Cells.E} {s m L H F : ℝ}

/-- Host triangle with an arbitrary third vertex, viewed along z. -/
theorem apex_fit (k : Vertex) (a : 0 ≤ ix x 0 k ∧ ix x 0 k ≤ 1)
    (ph : 0 < ix x 1 k) (ps : 0 ≤ s)
    (u : ∀ i, m ≤ ix x 1 i ∧ ix x 1 i ≤ ix x 1 k)
    (v : ∀ i j, ix x 2 i - ix x 2 j ≤ F)
    (room : s * (ix x 1 k * (ix x 1 k - m) + F) ≤ ix x 1 k) :
    Witness (geom x) s := by
  let A : Space := !₂[1,0,0]
  let B : Space := !₂[0,1,0]
  let C : Space := !₂[0,0,1]
  have proj (i : Vertex) : (ix x 0 i,ix x 1 i) ∈ panel (geom x) A B := by
    have h : shot A B (geom x i) = (ix x 0 i,ix x 1 i) := by
      rw [geom_eq];norm_num [shot,A,B,Flat.geom,Five.triple]
    rw [←h];exact corner i
  apply EndView.apply_shift (A:=A) (B:=B) (C:=B) (D:=C)
    (X:=ix x 1) (Y:=ix x 2)
    (by simp only [A,B,Tetra.Expansion.Ortho2,Five.triple];norm_num)
    (by simp only [B,C,Tetra.Expansion.Ortho2,Five.triple];norm_num)
    (proj 0) (proj 1) (proj k) ph
  · intro i
    rw [geom_eq];norm_num [shot,B,C,Flat.geom,Five.triple]
  · exact widths a.1 a.2 ph.le ps (fun i j => sub_le_sub (u i).2 (u j).1) v room

/-- The quadratic clearance is worst at one of the two end heights. -/
theorem between {h : ℝ} (ps : 0 ≤ s) (lo : L ≤ h) (hi : h ≤ H)
    (left : s * (L*(L-m)+F) ≤ L) (right : s * (H*(H-m)+F) ≤ H) :
    s * (h*(h-m)+F) ≤ h := by
  have line : (s*(H+L-m)-1)*h + s*(F-L*H) ≤ 0 := by
    rcases le_total 0 (s*(H+L-m)-1) with b|b
    · linarith only [right,mul_le_mul_of_nonneg_left hi b]
    · linarith only [left,mul_le_mul_of_nonpos_left lo b]
  linarith only [line,mul_nonneg ps (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))]

theorem highest (ps : 0 ≤ s) (pl : 0 < L)
    (xs : ∀ i, 0 ≤ ix x 0 i ∧ ix x 0 i ≤ 1)
    (ys : ∀ i, m ≤ ix x 1 i ∧ ix x 1 i ≤ H)
    (zs : ∀ i j, ix x 2 i - ix x 2 j ≤ F)
    (peak : ∃ i, L ≤ ix x 1 i)
    (left : s * (L*(L-m)+F) ≤ L) (right : s * (H*(H-m)+F) ≤ H) :
    Witness (geom x) s := by
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ (ix x 1) Finset.univ_nonempty
  obtain ⟨j,hj⟩ := peak
  have lo := hj.trans (top j (Finset.mem_univ j))
  exact apex_fit k (xs k) (pl.trans_le lo) ps
    (fun i => ⟨(ys i).1,top i (Finset.mem_univ i)⟩) zs (between ps lo (ys k).2 left right)

theorem cover {Z : ℝ} (full : Full (geom x))
    (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (b : 0 ≤ x 2 ∧ x 2 ≤ 1) (c : 0 ≤ x 5 ∧ x 5 ≤ 1)
    (hm : m ≤ 0) (pl : 0 < L) (h : L ≤ x 1 ∧ x 1 ≤ H)
    (y : m ≤ x 3 ∧ x 3 ≤ H) (z : |x 4| ≤ Z)
    (u : m ≤ x 6 ∧ x 6 ≤ H) (v : |x 7| ≤ Z)
    (ps : 0 < s)
    (left : s * (L*(L-m)+2*Z) ≤ L) (right : s * (H*(H-m)+2*Z) ≤ H) :
    s ≤ number (hull (geom x)) := by
  have hp : 0 ≤ x 1 := pl.le.trans h.1
  have hi := hp.trans h.2
  have hz := (abs_nonneg _).trans z
  have zz (i : Vertex) : |ix x 2 i| ≤ Z := by
    fin_cases i <;> first | exact z | exact v | exact (abs_zero.trans_le hz)
  apply Five.lower full ps
  apply highest ps.le pl _ _ _ ⟨2,h.1⟩ left right
  · intro i
    fin_cases i
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact a
    · exact b
    · exact c
  · intro i
    fin_cases i
    · exact ⟨hm,hi⟩
    · exact ⟨hm,hi⟩
    · exact ⟨hm.trans hp,h.2⟩
    · exact y
    · exact u
  · intro i j
    linarith only [(abs_le.mp (zz i)).2,(abs_le.mp (zz j)).1]

theorem broad (full : Full (geom x))
    (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (b : 0 ≤ x 2 ∧ x 2 ≤ 1) (c : 0 ≤ x 5 ∧ x 5 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.69)
    (y : 0 ≤ x 3 ∧ x 3 ≤ 0.69) (z : |x 4| ≤ 0.095)
    (u : 0 ≤ x 6 ∧ x 6 ≤ 0.69) (v : |x 7| ≤ 0.095) :
    6900/6661 ≤ number (hull (geom x)) :=
  cover full a b c le_rfl (by norm_num) h y z u v (by norm_num) (by norm_num) (by norm_num)

theorem straddle (full : Full (geom x))
    (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (b : 0 ≤ x 2 ∧ x 2 ≤ 1) (c : 0 ≤ x 5 ∧ x 5 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.61)
    (y : -0.12 ≤ x 3 ∧ x 3 ≤ 0.61) (z : |x 4| ≤ 0.069)
    (u : -0.12 ≤ x 6 ∧ x 6 ≤ 0.61) (v : |x 7| ≤ 0.069) :
    6100/5833 ≤ number (hull (geom x)) :=
  cover full a b c (by norm_num) (by norm_num) h y z u v (by norm_num) (by norm_num) (by norm_num)

theorem broad_strict (full : Full (geom x))
    (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (b : 0 ≤ x 2 ∧ x 2 ≤ 1) (c : 0 ≤ x 5 ∧ x 5 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.69)
    (y : 0 ≤ x 3 ∧ x 3 ≤ 0.69) (z : |x 4| ≤ 0.095)
    (u : 0 ≤ x 6 ∧ x 6 ≤ 0.69) (v : |x 7| ≤ 0.095) :
    Origin.scale < number (hull (geom x)) :=
  lt_of_lt_of_le (by linarith only [Passage5.endpoints.2]) (broad full a b c h y z u v)

theorem straddle_strict (full : Full (geom x))
    (a : 0 ≤ x 0 ∧ x 0 ≤ 1) (b : 0 ≤ x 2 ∧ x 2 ≤ 1) (c : 0 ≤ x 5 ∧ x 5 ≤ 1)
    (h : 0.3 ≤ x 1 ∧ x 1 ≤ 0.61)
    (y : -0.12 ≤ x 3 ∧ x 3 ≤ 0.61) (z : |x 4| ≤ 0.069)
    (u : -0.12 ≤ x 6 ∧ x 6 ≤ 0.61) (v : |x 7| ≤ 0.069) :
    Origin.scale < number (hull (geom x)) :=
  lt_of_lt_of_le (by linarith only [Passage5.endpoints.2]) (straddle full a b c h y z u v)

#print axioms highest
#print axioms broad
#print axioms broad_strict
#print axioms straddle_strict
#print axioms straddle
end Five.Broad8
