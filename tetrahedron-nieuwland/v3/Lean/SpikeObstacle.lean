import SpikeSparse
import SparseDet
noncomputable section
namespace Tetra.Spike.Obstacle
open Tetra Tetra.Sparse Matrix

set_option maxHeartbeats 2500000

theorem some_bad {p₀ : ℝ} (hp₀ : Root p₀) (W : Mat) (hw : stochastic W) :
    ∃ x : Row, F p₀ (mv W x) < (4/(4-p₀))*F p₀ x := by
  let K := Set.Icc (0 : Row) 1
  let p : Row := ![1,0,0,0]
  have hp : p ∈ K := by
    constructor <;> intro i <;> fin_cases i <;> simp [p]
  have ep : 0 < F p₀ p := by
    norm_num [F,p]
    have d : 0 < 6-2*p₀ := by linarith [hp₀.hi]
    have h := (lt_div_iff₀ d).mpr (show (-1:ℝ)*(6-2*p₀)<p₀-2 by linarith [hp₀.hi])
    linarith
  have cv : Continuous (F p₀) := by
    unfold F
    fun_prop
  have compact : IsCompact K := isCompact_Icc
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn ⟨p,hp⟩ cv.continuousOn
  have hm : mv W x ∈ K := by
    constructor
    · intro i
      exact Finset.sum_nonneg (fun j _ => mul_nonneg ((hw i).1 j) (hx.1 j))
    · intro i
      calc
        mv W x i ≤ ∑ j, W i j := Finset.sum_le_sum
          (fun j _ => mul_le_of_le_one_right ((hw i).1 j) (hx.2 j))
        _ = 1 := (hw i).2
  have pos : 0 < F p₀ x := ep.trans_le (hmax hp)
  have bigger : 1 < (4/(4-p₀)) := by
    apply (one_lt_div (by linarith [hp₀.hi])).mpr
    linarith [hp₀.lo]
  exact ⟨x,lt_of_le_of_lt (hmax hm) (lt_mul_of_one_lt_left pos bigger)⟩

def dif (x : Row) : V3 := ![x 0-x 3,x 1-x 3,x 2-x 3]

theorem det_block {p₀ : ℝ} (hp₀ : Root p₀) (W : Mat) (hw : stochastic W) (u v : Row) (m : S3)
    (s : mᵀ = m) (hd : 0 ≤ m.det)
    (k : ℝ) (hk : 0 < k)
    (r : ∀ x, k*(F p₀ (mv W x) - (4/(4-p₀))*F p₀ x) = B m (dif x) (dif x)) :
    ¬ Spike.grows p₀ W u v := by
  intro h
  have pos (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
      0 < B m (a • dif u + b • dif v) (a • dif u + b • dif v) := by
    have e : dif (fun i => a*u i+b*v i) = a • dif u + b • dif v := by
      funext i; fin_cases i <;> simp [dif] <;> ring
    rw [← e,← r]
    exact mul_pos hk (sub_pos.mpr (h a b hne))
  obtain ⟨x,hx⟩ := some_bad hp₀ W hw
  have h0 := all_nonneg m s hd _ _ pos (dif x)
  rw [← r] at h0
  exact (not_le.mpr hx) (sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hk))

def nonpos2 (x y w : ℝ) := x ≤ 0 ∧ y ≤ 0 ∧ 0 ≤ x*y-w^2

theorem pair_found (x y z u v w : ℝ) (tr : x+y+z ≤ 0)
    (sg : 0 ≤ x*y+y*z+z*x-u^2-v^2-w^2) :
    nonpos2 x y w ∨ nonpos2 y z u ∨ nonpos2 z x v := by
  have aux (a b c d e f : ℝ) (ha : 0 < a) (hs : a+b+c ≤ 0)
      (h : 0 ≤ a*b+b*c+c*a-d^2-e^2-f^2) : nonpos2 b c d := by
    have h1 : 0 < b*c-d^2 := by
      nlinarith only [h,sq_nonneg e,sq_nonneg f,
        mul_neg_of_pos_of_neg ha (show b+c < 0 by linarith)]
    have h2 : 0 < b*c := by nlinarith [sq_nonneg d]
    refine ⟨?_,?_,h1.le⟩
    · by_contra! hb
      have hc := pos_of_mul_pos_right h2 hb.le
      linarith
    · by_contra! hc
      have hb := pos_of_mul_pos_left h2 hc.le
      linarith
  by_cases hx : 0 < x
  · exact .inr (.inl (aux x y z u v w hx tr sg))
  by_cases hy : 0 < y
  · exact .inr (.inr (aux y z x v w u hy (by linarith) (by linarith)))
  by_cases hz : 0 < z
  · exact .inl (aux z x y w u v hz (by linarith) (by linarith))
  by_cases h : 0 ≤ x*y-w^2
  · exact .inl ⟨le_of_not_gt hx,le_of_not_gt hy,h⟩
  by_cases h' : 0 ≤ y*z-u^2
  · exact .inr (.inl ⟨le_of_not_gt hy,le_of_not_gt hz,h'⟩)
  exact .inr (.inr ⟨le_of_not_gt hz,le_of_not_gt hx,by linarith⟩)

theorem pair_le {x y w : ℝ} (h : nonpos2 x y w) (a b : ℝ) :
    x*a^2 + 2*w*a*b + y*b^2 ≤ 0 := by
  obtain ⟨hx,hy,hd⟩ := h
  rcases hx.eq_or_lt with e|hn
  · have hw : w=0 := by nlinarith
    rw [e,hw]
    linarith [mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg b)]
  apply nonpos_of_mul_nonneg_right _ hn
  linarith only [sq_nonneg (x*a+w*b),mul_nonneg hd (sq_nonneg b)]

def sigma (m : S3) : ℝ :=
  m 0 0*m 1 1 + m 1 1*m 2 2 + m 2 2*m 0 0 - m 1 2^2 - m 2 0^2 - m 0 1^2

theorem obstruct {p₀ : ℝ} (hp₀ : Root p₀) (W : Mat) (hw : stochastic W) (u v : Row) (m : S3)
    (s : mᵀ = m)
    (h : 0 ≤ m.det ∨ (m 0 0+m 1 1+m 2 2 ≤ 0 ∧ 0 ≤ sigma m))
    (k : ℝ) (hk : 0 < k)
    (r : ∀ x, k*(F p₀ (mv W x) - (4/(4-p₀))*F p₀ x) = B m (dif x) (dif x)) :
    ¬ Spike.grows p₀ W u v := by
  rcases h with hd | ⟨ht,hs⟩
  · exact det_block hp₀ _ hw u v m s hd k hk r
  intro g
  have cut (i : Fin 3) : ∃ z, (dif z) i = 0 ∧ 0 < B m (dif z) (dif z) := by
    have ex : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*(dif u i) + b*(dif v i) = 0 := by
      by_cases h : dif u i = 0
      · exact ⟨1,0,.inl one_ne_zero,by simp [h]⟩
      · exact ⟨-dif v i,dif u i,.inr h,by ring⟩
    obtain ⟨a,b,hne,eq⟩ := ex
    refine ⟨fun j => a*u j+b*v j,?_,?_⟩
    · fin_cases i <;> simp [dif] at eq ⊢ <;> linarith
    · rw [← r]
      exact mul_pos hk (sub_pos.mpr (g a b hne))
  have eq (i j : Fin 3) : m j i = m i j := congrArg (fun A : S3 => A i j) s
  have q (z : V3) : B m z z =
      m 0 0*z 0^2 + m 1 1*z 1^2 + m 2 2*z 2^2 +
      2*m 1 2*z 1*z 2 + 2*m 2 0*z 2*z 0 + 2*m 0 1*z 0*z 1 := by
    simp only [B,dotProduct,mulVec,Fin.sum_univ_three,eq 0 1,eq 1 2,eq 2 0]
    ring
  rcases pair_found _ _ _ (m 1 2) (m 2 0) (m 0 1) ht hs with h|h|h
  · obtain ⟨z,hz,pos⟩ := cut 2
    rw [q,hz] at pos
    linarith only [pos,pair_le h (dif z 0) (dif z 1)]
  · obtain ⟨z,hz,pos⟩ := cut 0
    rw [q,hz] at pos
    linarith only [pos,pair_le h (dif z 1) (dif z 2)]
  · obtain ⟨z,hz,pos⟩ := cut 1
    rw [q,hz] at pos
    linarith only [pos,pair_le h (dif z 2) (dif z 0)]
#print axioms obstruct
end Tetra.Spike.Obstacle
