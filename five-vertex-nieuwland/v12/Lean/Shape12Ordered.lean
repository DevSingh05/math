import Shape12Separation
noncomputable section
namespace Five.Shape12.Test
open Tetra Real Five.Swivel
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000

abbrev Pairs := { z : Fin 4 × Fin 4 // z.1 < z.2 }

theorem clean (a q d : ℝ) (p : 0 < d) (h : 0.77*d ≤ |a|)
    (rel : ∀ z, |coord q d z| ≤ |a|) (x y : Fin 4 → ℝ) :
    ∃ z, ∀ i j, ¬small a (coord q d z) d (x i-x j) (y i-y j) := by
  classical
  have hit : ∃ z, ∀ t : Pairs, ¬small a (coord q d z) d
      (x t.val.1-x t.val.2) (y t.val.1-y t.val.2) := by
    by_contra! neg
    choose f hf using neg
    have inj : Function.Injective f := by
      intro i j e
      have u := hf i
      rw [e] at u
      exact one p h rel u (hf j)
    have u := Fintype.card_le_of_injective f inj
    exact (show ¬Fintype.card (Fin 7) ≤ Fintype.card Pairs by decide +kernel) u
  obtain ⟨z,g⟩ := hit
  refine ⟨z,fun i j => ?_⟩
  rcases lt_trichotomy i j with r|rfl|r
  · exact g ⟨(i,j),r⟩
  · simp [small,L]
  intro k
  apply g ⟨(j,i),r⟩
  let b := coord q d z
  change small a b d (x j-x i) (y j-y i)
  change small a b d (x i-x j) (y i-y j) at k
  rw [show x j-x i= -(x i-x j) from (neg_sub _ _).symm,
      show y j-y i= -(y i-y j) from (neg_sub _ _).symm]
  have sym (X Y : ℝ) : small a b d X Y → small a b d (-X) (-Y) := by
    unfold small L
    rw [show a*(-X)+b*(-Y)= -(a*X+b*Y) by ring,
      show a*(-Y)-b*(-X) = -(a*Y-b*X) by ring,abs_neg,abs_neg,neg_sq,neg_sq]
    exact id
  exact sym _ _ k

def angle (m a b x y : ℝ) :=
  (m/15)^2*(1+(a^2+b^2))*(a*y-b*x)^2 ≤ (a^2+b^2)*(a*x+b*y)^2 ∧
  (m/15)^2*(1+(a^2+b^2))*(a*x+b*y)^2 ≤ (a^2+b^2)*(a*y-b*x)^2

lemma estimate {p q a b m x y : ℝ} (pm : 0 < m) (sm : m ≤ 1/1000)
    (ap : |a-p| ≤ 0.77*(weight p q*m))
    (bq : |b-q| ≤ 0.6*(weight p q*m))
    (bound : ¬small a b (weight p q*m) x y) : angle m a b x y := by
  let W := weight p q
  have pw : 0<W := weight_pos p q
  let d := W*m
  have s2 := pow_le_pow_left₀ pm.le sm 2
  have k : 1+(a^2+b^2) ≤ 1.101*W^2 := by
    unfold W
    linarith only [Axes.estimate_sq ap,Axes.estimate_sq bq,weight_eq p q,
      mul_le_mul_of_nonneg_left s2 (sq_nonneg (weight p q)),sq_nonneg (weight p q)]
  have price : (m/15)^2*(1+(a^2+b^2)) ≤ (0.07*d)^2 := by
    unfold d;linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg m),mul_nonneg (sq_nonneg W) (sq_nonneg m)]
  have use_price {A B : ℝ} (e : A^2+B^2=(a^2+b^2)*(x^2+y^2))
      (g : 0.07*d*L x y ≤ |B|) :
      (m/15)^2*(1+(a^2+b^2))*A^2 ≤ (a^2+b^2)*B^2 := by
    have u := pow_le_pow_left₀ (mul_nonneg (show (0:ℝ)≤0.07*d by unfold d;positivity)
      (lpos x y)) g 2
    rw [mul_pow,l2,sq_abs] at u
    have z : A^2 ≤ (a^2+b^2)*(x^2+y^2) := by linarith only [e,sq_nonneg B]
    linarith only [mul_le_mul_of_nonneg_right price (sq_nonneg A),
      mul_le_mul_of_nonneg_left z (sq_nonneg (0.07*d)),
      mul_le_mul_of_nonneg_left u (show 0≤a^2+b^2 by positivity)]
  unfold small at bound
  push Not at bound
  exact ⟨use_price (by ring) bound.1,use_price (by ring) bound.2⟩
theorem ordered (I : Finset Vertex) (few : I.card ≤ 4)
    (p q m : ℝ) (pm : 0 < m) (sm : m ≤ 1/1000) (ord : |q| ≤ |p|)
    (x y : Vertex → ℝ) :
    ∃ a b : ℝ, |a-p| ≤ 0.77*(weight p q*m) ∧ |b-q| ≤ 0.6*(weight p q*m) ∧
    (m/2)^2 ≤ a^2+b^2 ∧ ∀ i ∈ I, ∀ j ∈ I, angle m a b (x i-x j) (y i-y j) := by
  let d := weight p q*m
  have dp : 0 < d := mul_pos (weight_pos p q) pm
  obtain ⟨a,t,e⟩ : ∃ a : ℝ, |a-p| ≤ 0.77*d ∧ |a|=|p|+0.77*d := by
    rcases le_total p 0 with r|r
    · refine ⟨p-0.77*d,?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonpos r,abs_of_nonpos (by linarith : p-0.77*d≤0)];ring
    · refine ⟨p+0.77*d,?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonneg r,abs_of_nonneg (by linarith : 0≤p+0.77*d)]
  have ah : 0.77*d ≤ |a| := by linarith only [abs_nonneg p,e]
  have rel (k) : |coord q d k| ≤ |a| := by
    have o := abs_add_le (coord q d k-q) q
    rw [sub_add_cancel] at o
    linarith only [o,ord,e,dp,close (q:=q) dp k]
  obtain ⟨J,sub,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I)
    few (show 4 ≤ (Finset.univ : Finset Vertex).card by decide +kernel)
  let f := Finset.equivFinOfCardEq card
  obtain ⟨k,u⟩ := clean a q d dp ah rel (fun i => x (f.symm i).val) (fun i => y (f.symm i).val)
  have bm := close (q:=q) dp k
  refine ⟨a,coord q d k,t,bm,?_,?_⟩
  · have z : m/2 ≤ |a| := by
      unfold d at ah
      linarith only [pm,ah,mul_le_mul_of_nonneg_right (weight_lo p q) pm.le]
    have v := pow_le_pow_left₀ (by positivity : 0≤m/2) z 2
    rw [sq_abs] at v
    linarith only [v,sq_nonneg (coord q d k)]
  intro i hi j hj
  apply estimate pm sm t bm
  simpa only [Equiv.symm_apply_apply] using u (f ⟨i,sub hi⟩) (f ⟨j,sub hj⟩)
#print axioms ordered
end Five.Shape12.Test
