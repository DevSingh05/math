import Variance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real
namespace Tetra
namespace Hard
set_option maxHeartbeats 4000000

def K : ℝ := 18-12*√2
lemma K_bounds : 1.029 < K ∧ K < 1.03 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hl : (141421 : ℝ)/100000 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hu : √2 < (141422 : ℝ)/100000 := by nlinarith
  unfold K
  constructor <;> linarith

lemma kill (p q : ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*p+b*q=0 := by
  by_cases h : p = 0
  · exact ⟨1,0,Or.inl one_ne_zero, by simp [h]⟩
  · exact ⟨-q,p,Or.inr h,by ring⟩

def quad (A B C x y : ℝ) := A*x^2 + 2*B*x*y + C*y^2

lemma must_pos (A B C p q r s : ℝ)
    (g : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < quad A B C (a*p+b*q) (a*r+b*s)) :
    0 < C ∧ 0 < A*C-B^2 := by
  obtain ⟨a,b,hn,hz⟩ := kill p q
  have h := g a b hn
  rw [hz,quad] at h
  have hc : 0 < C := by
    by_contra! nh
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg nh (sq_nonneg (a*r+b*s))]
  refine ⟨hc, ?_⟩
  obtain ⟨i,j,ne,he⟩ := kill (B*p+C*r) (B*q+C*s)
  have hd := mul_pos hc (g i j ne)
  have id : C * quad A B C (i*p+j*q) (i*r+j*s) =
      (A*C-B^2)*(i*p+j*q)^2 + (i*(B*p+C*r)+j*(B*q+C*s))^2 := by
    unfold quad; ring
  rw [id, he] at hd
  by_contra! nh
  linarith only [hd,mul_nonpos_of_nonpos_of_nonneg nh (sq_nonneg (i*p+j*q))]

def X (z : Row) : ℝ := (z 0-z 1)/2
def Y (z : Row) : ℝ := (z 0+z 1-2*z 2)/6
def rest (z : Row) : ℝ := z 3-(z 0+z 1+z 2)/3

lemma obstruction {W : I → Row} {A B C : ℝ}
    (gram : ∀ z : Row, variance (mv W z) - K*variance z =
      quad A B C (X z) (Y z) - 3*K*(rest z)^2)
    {u v : Row} (g : grows W u v) : 0 < C ∧ 0 < A*C-B^2 := by
  apply must_pos A B C (X u) (X v) (Y u) (Y v)
  intro a b ne
  let z : Row := fun i => a*u i+b*v i
  have h : K * variance z < variance (mv W z) := g a b ne
  have eq := gram z
  rw [show X z = a*X u+b*X v by unfold X z;ring,
      show Y z = a*Y u+b*Y v by unfold Y z;ring] at eq
  have hk : 0 < K := by linarith [K_bounds.1]
  linarith only [h,eq,show 0 ≤ K*(rest z)^2 by positivity]

lemma estimate {a b : ℝ}  (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (cost : 0 < 27*(1-b)^2-24*K) :
    0 ≥ (12*a^2-4*a*b-12*a+3*b^2+2*b-8*K+11)*(27*(1-b)^2-24*K)
      - (-3*(b-1)*(2*a-3*b-1))^2 := by
  have k0 := K_bounds.1
  have k1 := K_bounds.2
  have cap : b < 1/20 := by
    by_contra! n
    nlinarith [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr b1)]
  let F := 3*(1-b)^2-3*K
  let G := -3*(1-b)^2+b*K+3*K
  let H := -3*b^2*K+3*b^2+4*b*K-6*b+2*K^2-5*K+3
  have neg : F < 0 := by unfold F; nlinarith
  suffices discr : 4*F*H-G^2 ≥ 0 by
    have bound : F*a^2+G*a+H ≤ 0 := by
      by_contra! n
      have h := mul_neg_of_neg_of_pos neg n
      linarith only [h,discr,sq_nonneg (2*F*a+G)]
    unfold F G H at bound
    linarith only [bound]
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have low : (141421 : ℝ)/100000 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have high : √2 < (141422 : ℝ)/100000 := by nlinarith
  have eg : 4*F*H-G^2 = (621-432*√2)*(3-2*√2-b)*(b-26*√2/17+37/17)*
      (b^2-2*b-15+32*√2/3) := by
    unfold F G H K
    linear_combination (36*(-32*b + 208*√2 - 295)*(3*b^2 - 6*b + 32*√2 - 45)/17)*t
  rw [eg]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (by unfold K at cost; linarith only [cost])

def poly (m z : ℝ) := 3*m^4-6*m^3-6*m^2*z-5*m^2*K+6*m^2+6*m*z+6*m*K-6*m+
    3*z^2-7*z*K+6*z+2*K^2-5*K+3

lemma poly_left {m : ℝ} (lo : 0 ≤ m) (hi : m ≤ 1) : poly m 0 ≤ 0 := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have eq : poly m 0 = 3*(m-3+2*√2)^2*(m-2*√2+1)*(m-2*√2+3) := by
    unfold poly K
    linear_combination (-24*(-m^2+m+2*(√2)^2-10*√2+10))*t
  rw [eq]
  have h1 : 0 ≤ 3*(m-3+2*√2)^2 := by positivity
  have h2 : m-2*√2+1 ≤ 0 := by nlinarith [Real.sqrt_nonneg 2]
  have h3 : 0 ≤ m-2*√2+3 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3

lemma poly_right (m : ℝ) : poly m (m^2) ≤ 0 := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have eq : poly m (m^2) = 3*(12*√2-17)*(4*m^2-2*m+8*√2-11) := by unfold poly K; ring
  rw [eq]
  apply mul_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · have h : (141421:ℝ)/100000 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith only [h,sq_nonneg (4*m-1)]

lemma poly_nonpos {m n : ℝ} (lo : 0 ≤ m) (hi : m ≤ 1) (cap : n^2 ≤ m^2) :
    poly m (n^2) ≤ 0 := by
  rcases (sq_nonneg n).eq_or_lt with h|h
  · rw [← h]
    exact poly_left lo hi
  have mp := lt_of_lt_of_le h cap
  have id : m^2*poly m (n^2) = (m^2-n^2)*poly m 0+n^2*poly m (m^2)-
      3*m^2*n^2*(m^2-n^2) := by unfold poly; ring
  have terms : m^2*poly m (n^2) ≤ 0 := by
    rw [id]
    have nz := sub_nonneg.mpr cap
    exact sub_nonpos.mpr (le_trans (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos nz (poly_left lo hi))
      (mul_nonpos_of_nonneg_of_nonpos h.le (poly_right m))) (by positivity))
  exact nonpos_of_mul_nonpos_right terms mp

end Hard
open Hard
set_option maxHeartbeats 5000000

theorem block_0102 (u v : Row) (a b : ℝ) (_a0 : 0 ≤ a) (_a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![b,0,1-b,0]] u v := by
  intro g
  have p := obstruction (A:=12*a^2-4*a*b-12*a+3*b^2+2*b-8*K+11)
    (B:=-3*(b-1)*(2*a-3*b-1)) (C:=27*(1-b)^2-24*K) (by
      intro z
      norm_num [variance,mv,Fin.sum_univ_four,quad,X,Y,rest]
      ring) g
  exact not_lt.mpr (estimate (a:=a) b0 b1 p.1) p.2

theorem block_0212 (u v : Row) (a b : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,b,1-b,0]] u v := by
  intro g
  let A := 3*a^2+2*a*b+3*b^2-8*K+8
  let B := 3*(a-b)*(3*a+3*b-2)
  let C := -3*(-9*a^2+6*a*b+12*a-9*b^2+12*b+8*K-12)
  have p := obstruction (A:=A) (B:=B) (C:=C) (by
      intro z
      norm_num [variance,mv,Fin.sum_univ_four,quad,X,Y,rest,A,B,C]
      ring) g
  have eq : A*C-B^2 = 96*poly ((a+b)/2) (((a-b)/2)^2) := by unfold A B C poly; ring
  have cap := poly_nonpos (m:=(a+b)/2) (n:=(a-b)/2) (by linarith)
      (by linarith) (by nlinarith [mul_nonneg a0 b0])
  linarith only [cap,eq,p.2]

namespace Hard

lemma pairwise (z : Row) (i j : I) : 2*(z i-z j)^2 ≤ variance z := by
  have h₁ : variance z = 2*(z 0-z 1)^2+2*(z 2-z 3)^2 + (z 0+z 1-z 2-z 3)^2 := by
    unfold variance; rw [Fin.sum_univ_four,Fin.sum_univ_four]; ring
  have h₂ : variance z = 2*(z 0-z 2)^2+2*(z 1-z 3)^2 + (z 0+z 2-z 1-z 3)^2 := by
    unfold variance; rw [Fin.sum_univ_four,Fin.sum_univ_four]; ring
  have h₃ : variance z = 2*(z 0-z 3)^2+2*(z 1-z 2)^2 + (z 0+z 3-z 1-z 2)^2 := by
    unfold variance; rw [Fin.sum_univ_four,Fin.sum_univ_four]; ring
  have p := sq_nonneg (z 0+z 1-z 2-z 3)
  have q := sq_nonneg (z 0+z 2-z 1-z 3)
  have r := sq_nonneg (z 0+z 3-z 1-z 2)
  have a := sq_nonneg (z 0-z 1)
  have b := sq_nonneg (z 0-z 2)
  have c := sq_nonneg (z 0-z 3)
  have d := sq_nonneg (z 1-z 2)
  have e := sq_nonneg (z 1-z 3)
  have f := sq_nonneg (z 2-z 3)
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

lemma pair_cost (W : I → Row) (hw : stochastic W) (z : Row) :
    2*(mv W z 2-mv W z 3)^2 ≤ variance z := by
  obtain ⟨i,_,low⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  obtain ⟨j,_,high⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have bound (k : I) : z i ≤ mv W z k ∧ mv W z k ≤ z j := by
    obtain ⟨pos,one⟩ := hw k
    constructor
    · calc
        _ = ∑ l, W k l * z i := by rw [← Finset.sum_mul,one,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun l h => mul_le_mul_of_nonneg_left (low l h) (pos l)
    · calc
        _ ≤ ∑ l, W k l * z j :=
          Finset.sum_le_sum fun l h => mul_le_mul_of_nonneg_left (high l h) (pos l)
        _ = _ := by rw [← Finset.sum_mul,one,one_mul]
  have bound2 : |mv W z 2-mv W z 3| ≤ z j-z i :=
    abs_le.mpr ⟨by linarith [bound 2,bound 3],by linarith [bound 2,bound 3]⟩
  have h : (mv W z 2-mv W z 3)^2 ≤ (z j-z i)^2 :=
    sq_le_sq.mpr (bound2.trans (le_abs_self _))
  linarith only [h,pairwise z j i]

lemma linear (W : I → Row) (u v : Row) (a b : ℝ) (i : I) :
    mv W (fun j => a*u j+b*v j) i = a*mv W u i+b*mv W v i := by
  unfold mv
  simp only [Fin.sum_univ_four]
  ring

end Hard

/-- A matching pair of rows leaves a direction with at most the original spread. -/
theorem block_repeated (u v : Row) (W : I → Row) (hw : stochastic W) (rep : W 0 = W 1) :
    ¬ grows W u v := by
  intro g
  obtain ⟨a,b,ne,he⟩ := kill (mv W u 2+mv W u 3-2*mv W u 0) (mv W v 2+mv W v 3-2*mv W v 0)
  let z : Row := fun i => a*u i+b*v i
  have eq : mv W z 0 = mv W z 1 := by unfold mv; rw [rep]
  have h : mv W z 2+mv W z 3-2*mv W z 0=0 := by
    unfold z; rw [linear,linear,linear]; linarith only [he]
  have s : variance (mv W z) = 2*(mv W z 2-mv W z 3)^2 := by
    unfold variance
    rw [Fin.sum_univ_four,Fin.sum_univ_four,← eq,show mv W z 3=2*mv W z 0-mv W z 2 by linarith]
    ring
  have p : 0 ≤ variance z := by linarith only [Hard.pairwise z 0 0,sq_nonneg (z 0 - z 0)]
  have hK : 1 ≤ K := by linarith [K_bounds.1]
  have h' : K*variance z < variance (mv W z) := g a b ne
  linarith only [h',mul_le_mul_of_nonneg_right hK p,s,pair_cost W hw z]

#print axioms block_repeated
#print axioms block_0102
#print axioms block_0212
end Tetra
