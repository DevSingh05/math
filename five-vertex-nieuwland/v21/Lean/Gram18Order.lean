import Gram18
import Mathlib.Algebra.Order.Rearrangement
/-! Among all six assignments, matching the side orders maximizes
the determinant gain. Without a reversal of order this construction
cannot give a strict enlargement. -/
noncomputable section
namespace Five.Gram18
open Real
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

def image (L g : Tri) (S : ℝ) : Tri := fun i => S*L i-g i^2

lemma profit (L g : Tri) (S : ℝ) (σ : Order) :
    (∑ i,extra L g S σ i) =
    (∑ i,image L g S i*L (σ i))-(∑ i,image L g S i*L i) := by
  have v (i) : extra L g S σ i =
      image L g S i*L (σ i)-image L g S i*L i+S/2*(L i^2-L (σ i)^2) := by
    unfold extra image;ring
  have z := Equiv.sum_comp σ (fun i => (L i)^2)
  simp only [v,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,z]
  ring

theorem best (L g : Tri) (S : ℝ) {σ : Order}
    (ord : Monovary (image L g S) (L ∘ σ)) (τ : Order) :
    (∑ i,extra L g S τ i) ≤ ∑ i,extra L g S σ i := by
  rw [profit,profit]
  apply sub_le_sub _ le_rfl
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using
    (ord.sum_mul_comp_perm_le_sum_mul (σ:=τ.trans σ.symm))

variable {a h d e t k : ℝ}
def sorted (a h d e t : ℝ) (σ : Order) :=
  Monovary (image (edge a h) (dot a h d e) (Grid16.length2 d e t)) (edge a h ∘ σ)

theorem sorting {σ : Order} (ord : sorted a h d e t σ) :
    wins a h d e t ↔ qualifies a h d e t (Grid16.trial^2) σ := by
  constructor
  · rintro ⟨τ,g,b⟩
    exact ⟨g,b.trans_le (mul_le_mul_of_nonneg_left (best _ _ _ ord τ) (sq_nonneg _))⟩
  exact fun z => ⟨σ,z⟩

theorem reversal (win : wins a h d e t) :
    ∃ i j, edge a h i < edge a h j ∧
      image (edge a h) (dot a h d e) (Grid16.length2 d e t) j <
      image (edge a h) (dot a h d e) (Grid16.length2 d e t) i := by
  by_contra! no
  have sort : sorted a h d e t (Equiv.refl _) := fun _ _ w => no _ _ w
  obtain ⟨tr,det⟩ := (sorting sort).mp win
  let S := Grid16.length2 d e t
  let k := Grid16.trial^2
  have pk : 1<k := by norm_num [k,Grid16.trial]
  have z : (∑ i,(dot a h d e i)^2) ≤ (d^2+e^2)*(∑ i,edge a h i) := by
    apply le_trans (b:=∑ i,(d^2+e^2)*edge a h i)
    · apply Finset.sum_le_sum
      intro i _
      fin_cases i <;> simp [edge,dot]
      · linarith only [sq_nonneg ((a-1)*e-h*d)]
      · linarith only [sq_nonneg (a*e-h*d)]
      linarith only [sq_nonneg e]
    rw [Finset.mul_sum]
  have q : 0 < S-k*t^2 := by
    have high := tr.trans_le (mul_le_mul_of_nonneg_left z (show 0≤k by linarith))
    change (k-1)*S*(∑ i,edge a h i) < k*((d^2+e^2)*(∑ i,edge a h i)) at high
    have l : 0≤∑ i,edge a h i := by simp [Fin.sum_univ_three,edge];positivity
    apply pos_of_mul_pos_right _ l
    unfold S Grid16.length2 at high ⊢
    linarith only [high]
  have hz : 0≤(k-1)*h^2*(S-k*t^2) := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr pk.le) (sq_nonneg _)) q.le
  simp [extra] at det
  exact det.not_ge hz
#print axioms sorting
#print axioms reversal
end Five.Gram18
