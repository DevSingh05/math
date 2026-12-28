import SparseDet
noncomputable section
open Matrix
namespace Tetra
namespace Sparse
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def two (p q : Row) : Mat := ![![1,0,0,0],![0,1,0,0],p,q]
def gram (p q : Row) : S3 :=
  let t (i j : I) := 3*(p i*p j + q i*q j)-p i*q j-q i*p j
  let a := t 1 1 - 2*(p 1 + q 1)
  let b := t 1 2 - (p 2 + q 2) + 1
  let c := t 1 3 - (p 3 + q 3) + 1
  let d := t 2 2 - 3
  let e := t 2 3 + 1
  let f := t 3 3 - 3
  !![a,b,c;b,d,e;c,e,f]

lemma gram_symmetric (p q : Row) : (gram p q)ᵀ = gram p q := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma gram_eval (p q : Row) (hp : Bary p) (hq : Bary q) (x : Row) :
    variance (mv (two p q) x) - variance x = B (gram p q) (diff x) (diff x) := by
  have p0 : p 0 = 1 - p 1 - p 2 - p 3 := by
    have h := hp.2; rw [Fin.sum_univ_four] at h; linarith
  have q0 : q 0 = 1 - q 1 - q 2 - q 3 := by
    have h := hq.2; rw [Fin.sum_univ_four] at h; linarith
  simp [variance,mv,two,Fin.sum_univ_four,p0,q0,B,diff,dotProduct,mulVec,Fin.sum_univ_three,gram]
  ring

lemma bound2 (p : Row) (hp : Bary p) : -1 ≤ p 2 - p 3 ∧ p 2 - p 3 ≤ 1 := by
  have h := hp.2; rw [Fin.sum_univ_four] at h
  constructor <;> linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 3]

lemma extreme (p : Row) (hp : Bary p) (h : p 2 - p 3 = 1) : p = ![0,0,1,0] := by
  have s := hp.2; rw [Fin.sum_univ_four] at s
  funext i; fin_cases i <;> simp <;> linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 3]

lemma extreme' (p : Row) (hp : Bary p) (h : p 2 - p 3 = -1) : p = ![0,0,0,1] := by
  have s := hp.2; rw [Fin.sum_univ_four] at s
  funext i; fin_cases i <;> simp <;> linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 3]

lemma endpoints (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (h : 8 ≤ 4*(a^2 + b^2) - (a+b)^2) :
    (a=1 ∧ b= -1) ∨ (a= -1 ∧ b=1) := by
  have aa : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have bb : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
  have eq : (a+b)^2 = 0 := by nlinarith [sq_nonneg (a+b)]
  have z := sq_eq_zero_iff.mp eq
  have e : (a-1)*(a+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with c|c
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma blocked (p q u v : Row) (hp : Bary p) (hq : Bary q) (hd : 0 ≤ (gram p q).det) :
    ¬ grows (two p q) u v := by
  intro g
  have test := block_all _ _ _ _ (gram_symmetric p q) (gram_eval p q hp hq)
    hd g ![0,0,1,-1]
  have e : 8 ≤ 4*((p 2-p 3)^2+(q 2-q 3)^2) - (p 2-p 3+(q 2-q 3))^2 := by
    norm_num [variance,mv,Fin.sum_univ_four,two] at test
    convert test using 1
  have large := growth _ _ _ g 1 0 (Or.inl one_ne_zero)
  rcases endpoints _ _ (bound2 p hp) (bound2 q hq) e with ⟨a,b⟩ | ⟨a,b⟩
  · rw [extreme p hp a, extreme' q hq b] at large
    simp [variance,mv,two,Fin.sum_univ_four] at large
  · rw [extreme' p hp a, extreme q hq b] at large
    simp [variance,mv,two,Fin.sum_univ_four] at large
    linarith

end Sparse
open Sparse

theorem block_distinct (u v z : Row) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![0,0,1,0],z] u v := by
  intro h
  let M : I → Row := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],z]
  let f (x : Row) := mv M x 3 - x 3
  have annih : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ f (combo u v a b) = 0 := by
    by_cases hu : f u = 0
    · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
      rw [show combo u v 1 0 = u by funext i; simp [combo], hu]
    refine ⟨-f v,f u,Or.inr hu,?_⟩
    unfold f
    rw [mv_lin]
    simp only [combo]
    ring
  obtain ⟨a,b,ne,eq⟩ := annih
  have id : mv M (combo u v a b) = combo u v a b := by
    funext i
    fin_cases i
    · simp [mv,M,Fin.sum_univ_four]
    · simp [mv,M,Fin.sum_univ_four]
    · simp [mv,M,Fin.sum_univ_four]
    · exact sub_eq_zero.mp eq
  have hh := growth M u v h a b ne
  rw [id] at hh
  exact lt_irrefl _ hh

end Tetra
