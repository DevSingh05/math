import TightCoreBall
import MassBall

/-! The radius calculation works directly around every positive
barycentric combination. Each coefficient may move by up to one fifth. -/
noncomputable section
namespace Five.Radon5
open Tetra Metric Meter
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private lemma deep_coordinates {a b u x y : ℝ} (a0 : 0 ≤ a ∧ a ≤ 1) (b0 : 0 ≤ b ∧ b ≤ 1)
    (u0 : |u| ≤ x) (h : 1/260 ≤ x) (v : 1/530 ≤ |y|)
    (p q r : ℝ) (px : |p| ≤ 1/7000) (qx : |q| ≤ 1/7000) (rx : |r| ≤ 1/7000)
    :
    ∃ i j k : ℝ,
      |i| ≤ 1321/7000 ∧ |i+j+k| ≤ 1321/7000 ∧ |j| ≤ 790/7000 ∧ |k| ≤ 530/7000 ∧
        p = i + a*j + b*k ∧ q = x*j + u*k ∧ r = y*k := by
  have yp : 0 < |y| := by linarith
  have xp : 0 < x := by linarith
  let k := r/y
  have kk : |k| ≤ 530/7000 := by
    rw [show k=r/y from rfl,abs_div,div_le_iff₀ yp];linarith
  let j := (q-u*k)/x
  have jj : |j| ≤ 790/7000 := by
    have uk := mul_le_mul u0 kk (abs_nonneg _) xp.le
    rw [show j=(q-u*k)/x from rfl,abs_div,abs_of_pos xp,div_le_iff₀ xp]
    exact (abs_sub _ _).trans (by rw [abs_mul];linarith)
  have control (s : ℝ) (ls : |s| ≤ 1) (t : ℝ) (lt : |t| ≤ 1) :
      |p+s*j+t*k| ≤ 1321/7000 := by
    have A := mul_le_mul ls jj (abs_nonneg _) zero_le_one
    have B := mul_le_mul lt kk (abs_nonneg _) zero_le_one
    rw [←abs_mul] at A B
    linarith only [px,A,B,abs_add_le p (s*j),abs_add_le (p+s*j) (t*k)]
  refine ⟨p-a*j-b*k,j,k,?_,?_,jj,kk,by ring,?_,?_⟩
  · rw [sub_eq_add_neg,sub_eq_add_neg,←neg_mul,←neg_mul]
    exact control _ (by rw [abs_le];constructor <;> linarith) _ (by rw [abs_le];constructor <;> linarith)
  · rw [show p-a*j-b*k+j+k=p+(1-a)*j+(1-b)*k by ring]
    exact control _ (by rw [abs_le];constructor <;> linarith) _ (by rw [abs_le];constructor <;> linarith)
  · unfold j; rw [mul_div_cancel₀ _ xp.ne'];ring
  · exact (mul_div_cancel₀ r (abs_pos.mp yp)).symm

def WellInside (P : Solid) : Prop :=
  ∀ w : Data, (∑ i, w i)=1 → ∀ d : ℝ, 0<d → (∀ i, d/5 ≤ w i) →
    closedBall (∑ i, w i • P i) (d/7000) ⊆ hull P

theorem ball_control {X Y Z : Rod.Data} (m : Standard X Y Z) (h : 1/260 < Y 2)
    (zz : ∃ i, 1/530 ≤ |Z i|) : WellInside (Flat.geom X Y Z) := by
  obtain ⟨x0,x1,y0,y1,z0,z1,z2,hx,disk,_⟩ := m
  obtain ⟨l,m⟩ := zz
  have U : |Y l| ≤ Y 2 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs];linarith [disk l,sq_nonneg (Z l)]
  let P := Flat.geom X Y Z
  intro w s d p small v hv
  let c := ∑ i, w i • P i
  have b (i : Fin 3) : |(v i-c i)/d| ≤ 1/7000 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    rw [mem_closedBall,dist_eq_norm] at hv
    have u := (v-c).norm_apply_le i
    rw [Real.norm_eq_abs] at u
    exact u.trans (by change ‖v-c‖ ≤ _ at hv;linarith)
  obtain ⟨i,j,k,mi,ms,mj,mk,e,f,r⟩ := deep_coordinates (hx 2) (hx l) U h.le m
    _ _ _ (b 0) (b 1) (b 2)
  have disj : l=3 ∨ l=4 := by
    fin_cases l
    · norm_num [z0] at m
    · norm_num [z1] at m
    · norm_num [z2] at m
    · exact Or.inl rfl
    · exact Or.inr rfl
  let u : Data := ![-(i+j+k),i,j,if l=3 then k else 0,if l=4 then k else 0]
  have tot : ∑ a,u a = 0 := by
    rcases disj with q|q <;> simp [u,q,Fin.sum_univ_five] <;> ring
  have lo (a : Vertex) : -(1/5) ≤ u a := by
    rw [abs_le] at mi ms mj mk
    fin_cases a <;> simp [u]
    all_goals try split_ifs
    all_goals linarith
  have rep : ∑ a, u a • P a = d⁻¹ • (v-c) := by
    have first (q : ℝ) : d⁻¹*q=q/d := by ring
    ext a
    rw [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,first]
    rcases disj with q|q <;> subst l <;> fin_cases a <;>
      norm_num [u,P,Flat.geom,Fin.sum_univ_five,x0,x1,y0,y1,z0,z1,z2] at e f r ⊢ <;>
      linarith only [e,f,r]
  let weights := fun a => w a+d*u a
  have sum : ∑ a,weights a = 1 := by
    simp only [weights,Finset.sum_add_distrib,s,←Finset.mul_sum,tot,mul_zero,add_zero]
  have nn : ∀ a ∈ Finset.univ, 0 ≤ weights a := by
    intro a _
    unfold weights
    linarith only [small a, mul_le_mul_of_nonneg_left (lo a) p.le]
  have q : (∑ a, weights a • P a) = v := by
    simp only [weights,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,rep,
      smul_inv_smul₀ p.ne']
    change c+(v-c)=v
    abel
  rw [←q]
  exact (convex_convexHull ℝ _).sum_mem nn sum (fun a _ => subset_convexHull _ _ (Set.mem_range_self a))
#print axioms ball_control
end Five.Radon5
