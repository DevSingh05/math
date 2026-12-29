import Shape12Slab
/-! The dual coordinates of the two transverse directions share
one Euclidean bound. The four weights may have unequal margins. -/
noncomputable section
namespace Five.Chord12
open Tetra Metric Meter Rod
set_option maxHeartbeats 4700000
set_option maxRecDepth 17000

lemma inverse {x u z p q r d : ℝ} (disk : u^2+z^2 ≤ x^2)
    (hx : 0<x) (hz : 1/233 ≤ |z|) (hd : 0 < d) (h : p^2+q^2+r^2 ≤ d^2) :
    |p| ≤ d ∧ |(q-u*(r/z))/x| ≤ 233*d ∧ |r/z| ≤ 233*d := by
  have nz : 0 < |z| := by linarith only [hz]
  have p0 : |p| ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs];linarith only [h,sq_nonneg q,sq_nonneg r]
  have r0 : |r| ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs];linarith only [h,sq_nonneg p,sq_nonneg q]
  have t : d ≤ 233*d*|z| := by linarith only [mul_le_mul_of_nonneg_left hz hd.le]
  refine ⟨p0,?_,by rw [abs_div,div_le_iff₀ nz];exact r0.trans t⟩
  have k : |q*z-u*r| ≤ d*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    have b := mul_le_mul (show q^2+r^2 ≤ d^2 by linarith only [h,sq_nonneg p])
      disk (by positivity) (by positivity)
    linarith only [b,sq_nonneg (q*u+r*z)]
  rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
  have e : q-u*(r/z) = (q*z-u*r)/z := by field_simp [abs_pos.mp nz]
  rw [e,abs_div,div_le_iff₀ nz]
  linarith only [k,mul_le_mul_of_nonneg_right t hx.le]

def budget (X : Data) (l : Vertex) : Data :=
  ![1+233*(1-X 2)+233*(1-X l),1+233*X 2+233*X l,233,
    if l=3 then 233 else 0,if l=4 then 233 else 0]

lemma charges {X Y Z : Data} (m : Standard X Y Z) (h : 0 < Y 2)
    {l : Vertex} (v : 1/233 ≤ |Z l|) :
    (∑ i,budget X l i)=934 ∧ (∀ i, budget X l i ≤ 467) ∧
    ∀ w : Data, (∑ i, w i)=1 → ∀ d : ℝ, 0<d → (∀ i, budget X l i*d ≤ w i) →
    closedBall (∑ i, w i • Flat.geom X Y Z i) d ⊆ hull (Flat.geom X Y Z) := by
  obtain ⟨x0,x1,y0,y1,z0,z1,z2,bds,disk,_⟩ := m
  have disj : l=3 ∨ l=4 := by
    fin_cases l <;> norm_num [z0,z1,z2] at *
  have lsum : (∑ i,budget X l i)=934 := by
    rcases disj with rfl|rfl <;> simp [budget,Fin.sum_univ_five] <;> ring
  have top (i : Vertex) : budget X l i ≤ 467 := by
    fin_cases i <;> simp [budget]
    all_goals try split_ifs
    all_goals linarith only [bds 2,bds l]
  refine ⟨lsum,top,?_⟩
  let P := Flat.geom X Y Z
  intro w s d pd low a mem
  let c := ∑ i, w i • P i
  let g := a-c
  have ph : (g 0)^2+(g 1)^2+(g 2)^2 ≤ d^2 := by
    have small : ‖g‖ ≤ d := by rw [mem_closedBall,dist_eq_norm] at mem;exact mem
    have A := pow_le_pow_left₀ (norm_nonneg _) small 2
    rw [←real_inner_self_eq_norm_sq, Swivel.scalar] at A
    simp only [sq] at A ⊢
    exact A
  let k := g 2/Z l
  let j := (g 1-Y l*k)/Y 2
  let i := g 0-X 2*j-X l*k
  have nz : Z l ≠ 0 := abs_pos.mp (by linarith : 0 < |Z l|)
  have hz : Z l*k=g 2 := mul_div_cancel₀ _ nz
  have hy : Y 2*j=g 1-Y l*k := mul_div_cancel₀ _ h.ne'
  have hx : i + X 2*j+X l*k=g 0 := by unfold i;ring
  obtain ⟨p,q,r⟩ := inverse (disk l) h v pd ph
  change |j| ≤ _ at q
  change |k| ≤ _ at r
  have pj := abs_le.mp q
  have pk := abs_le.mp r
  have pp := abs_le.mp p
  let e : Data := ![-(i+j+k),i,j,if l=3 then k else 0,if l=4 then k else 0]
  have tot : ∑ a,e a = 0 := by
    rcases disj with rfl|rfl <;> simp [e,Fin.sum_univ_five] <;> ring
  have lo (t : Vertex) : -(budget X l t*d) ≤ e t := by
    fin_cases t <;> simp [budget,e]
    · linarith only [hx,pp.2,mul_le_mul_of_nonneg_left pj.2 (sub_nonneg.mpr (bds 2).2),
        mul_le_mul_of_nonneg_left pk.2 (sub_nonneg.mpr (bds l).2)]
    · linarith only [hx,pp.1,mul_le_mul_of_nonneg_left pj.2 (bds 2).1,
        mul_le_mul_of_nonneg_left pk.2 (bds l).1]
    all_goals try split_ifs
    all_goals linarith only [pj,pk,pd]
  have rep : ∑ t, e t • P t = a-c := by
    change _ = g
    ext n
    rcases disj with rfl|rfl <;> fin_cases n <;>
      norm_num [e,P,Flat.geom,Fin.sum_univ_five,x0,x1,y0,y1,z0,z1,z2] at hx hy hz ⊢ <;>
      linarith only [hx,hy,hz]
  have sum : ∑ t, (w t+e t)=1 := by rw [Finset.sum_add_distrib,s,tot,add_zero]
  have nn : ∀ t ∈ Finset.univ, 0 ≤ w t+e t := by
    intro t _
    linarith only [low t,lo t]
  have eq : (∑ t, (w t+e t) • P t) = a := by
    simp only [add_smul,Finset.sum_add_distrib,rep]
    change c+(a-c)=a
    abel
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nn sum (fun t _ => subset_convexHull _ _ (Set.mem_range_self t))
#print axioms charges
end Five.Chord12
