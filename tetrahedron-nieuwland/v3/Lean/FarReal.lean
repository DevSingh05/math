import FarTest
namespace Tetra.Far
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section

def lengths (x : Gap) : Edges :=
  let a := 1-x 0
  let b := 1-x 1
  let c := 1-x 2
  let d := 1-x 3
  let e := 1-x 4
  ![![0,1,a,b],![1,0,c,d],![a,c,0,e],![b,d,e,0]]

def gaps (e : Edges) : Gap := ![1-e 0 2, 1-e 0 3, 1-e 1 2, 1-e 1 3, 1-e 2 3]

theorem reassemble (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1) : lengths (gaps e) = e := by
  funext i j
  obtain ⟨z,s⟩ := rd
  fin_cases i <;> fin_cases j <;> simp [lengths,gaps,ab,z] <;> first | exact s _ _ | rw [s,ab]

theorem cast_table (v : Vertex) (i j : I) :
    (table v i j : ℝ) = D * lengths (decode v) i j := by
  have d := den
  fin_cases i <;> fin_cases j <;> simp [table,lengths,decode] <;> field_simp

theorem mix_lengths {s : Cell} {x : Gap}
    (w : J → ℝ) (sw : ∑ r, w r = 1)
    (vx : ∀ k, x k = ∑ r, w r * decode (s r) k) (i j : I) :
    lengths x i j = ∑ r, w r * lengths (decode (s r)) i j := by
  fin_cases i <;> fin_cases j <;> simp [lengths, mul_sub, Finset.sum_sub_distrib, sw, ← vx]

def rv (p : W) : Row := fun i => p i
def rm (m : A) : I → Row := fun i j => (m i j : ℝ) / 4000

theorem cast_sum (p : W) : ∑ i, rv p i = (∑ i, p i : ℤ) := by simp [rv]
theorem cast_bary (m : A) (i : I) (h : (∀ j, 0 ≤ m i j) ∧ (∑ j, m i j) = 4000) : Bary (rm m i) := by
  refine ⟨fun j => div_nonneg (by exact_mod_cast h.1 j) (by norm_num), ?_⟩
  simp only [rm,← Finset.sum_div,← Int.cast_sum,h.2]
  norm_num

theorem cast_transport (m : A) (p : W) (j : I) :
    rv (transport m p) j = 4000 * push (rm m) (rv p) j := by
  simp [transport,rv,push,rm,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

def bil (e : Edges) (u v : Row) : ℝ := -(∑ i, ∑ j, u i * v j * e i j)
theorem cast_inner (v : Vertex) (p q : W) :
    (inner (table v) p q : ℝ) = D * bil (lengths (decode v)) (rv p) (rv q) := by
  simp only [inner, Int.cast_neg, Int.cast_sum, Int.cast_mul, cast_table,
    bil, rv, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem bil_transport (e : Edges) (m : A) (p q : W) :
    bil e (rv (transport m p)) (rv (transport m q)) =
    16000000 * bil e (push (rm m) (rv p)) (push (rm m) (rv q)) := by
  simp only [bil, cast_transport, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def gain (price : ℤ) (e : Edges) (m : I → Row) (p q : Row) :=
  bil e (push m p) (push m q) - (price:ℝ)/160000 * bil e p q

theorem cast_score (price : ℤ) (v : Vertex) (m : A) (p q : W) :
    (score price m p q v : ℝ) = 16000000 * D * gain price (lengths (decode v)) (rm m) (rv p) (rv q) := by
  simp only [score, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_inner, bil_transport,gain]
  ring

def lin (u v : Row) (x y : ℝ) : Row := fun i => x * u i + y * v i

theorem bil_lin (e : Edges) (u v : Row) (x y : ℝ) :
    bil e (lin u v x y) (lin u v x y) =
      x^2 * bil e u u + x*y * (bil e u v + bil e v u) + y^2 * bil e v v := by
  simp only [bil, lin, mul_add, mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib, ← neg_add]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem push_lin (m : I → Row) (u v : Row) (x y : ℝ) :
    push m (lin u v x y) = lin (push m u) (push m v) x y := by
  funext i
  simp only [push,lin,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

theorem gain_lin (price : ℤ) (e : Edges) (m : I → Row) (u v : Row) (x y : ℝ) :
    gain price e m (lin u v x y) (lin u v x y) =
      x^2 * gain price e m u u + x*y * (gain price e m u v + gain price e m v u) + y^2 * gain price e m v v := by
  simp only [gain,push_lin,bil_lin]
  ring

theorem quadratic {a b c x y : ℝ} (ha : 0 < a) (hb : b^2 < 4*a*c)
    (nonzero : x ≠ 0 ∨ y ≠ 0) : 0 < x^2*a + x*y*b + y^2*c := by
  by_cases hy : y = 0
  · have hx := nonzero.resolve_right (not_not.mpr hy)
    simpa [hy] using mul_pos (sq_pos_of_ne_zero hx) ha
  suffices 0 < 4*a*(x^2*a + x*y*b + y^2*c) by
    exact pos_of_mul_pos_right this (by positivity)
  have hs := mul_pos (sq_pos_of_ne_zero hy) (sub_pos.mpr hb)
  nlinarith only [hs,sq_nonneg (2*a*x+b*y)]

theorem corner (price : ℤ) (m : A) (p q : W) (v : Vertex) (h : rankCheck price m p q v)
    (x y : ℝ) (nz : x ≠ 0 ∨ y ≠ 0) :
    0 < gain price (lengths (decode v)) (rm m) (lin (rv p) (rv q) x y) (lin (rv p) (rv q) x y) := by
  unfold rankCheck at h
  dsimp only at h
  have ha : 0 < (score price m p p v : ℝ) := by exact_mod_cast h.1
  have hb : ((score price m p q v : ℝ) + (score price m q p v : ℝ))^2 <
      4 * (score price m p p v : ℝ) * (score price m q q v : ℝ) := by exact_mod_cast h.2
  have hp := quadratic ha hb nz
  simp only [cast_score] at hp
  rw [gain_lin]
  have hd : 0 < 16000000 * (D : ℝ) := mul_pos (by norm_num) den
  apply pos_of_mul_pos_right _ hd.le
  linarith only [hp]

end
end Tetra.Far
