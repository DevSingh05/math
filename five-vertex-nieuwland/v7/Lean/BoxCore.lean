import UniformBound

/-! A closed search domain and a common ball at the five-point centroid.
The two remaining points need not lie inside the transverse radius. -/
noncomputable section
namespace Five.Box7
open Tetra Metric Meter Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def core : Set Cells.E := {x | ‖x‖ ≤ 1 ∧ 1/260 ≤ x 1 ∧
  (∃ i, 1/530 ≤ |Cells.ix x 2 i|) ∧ (∀ i j, dist (Cells.geom x i) (Cells.geom x j) ≤ 1)}

theorem compact : IsCompact core := by
  apply (isCompact_closedBall (0:Cells.E) 1).of_isClosed_subset
  · unfold core
    simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
    refine IsClosed.inter (isClosed_le continuous_norm continuous_const)
      (IsClosed.inter (isClosed_le continuous_const (continuous_apply _)) (IsClosed.inter ?_ ?_))
    · apply isClosed_iUnion_of_finite
      intro i
      have c : Continuous (fun x => Cells.ix x 2 i) :=
        continuousOn_univ.mp (Cells.coord i 2).continuousOn
      exact isClosed_le continuous_const c.abs
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      exact isClosed_le (((continuous_apply i).comp Cells.geom_cont).dist
        ((continuous_apply j).comp Cells.geom_cont)) continuous_const
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hx.1

def centroid (P : Solid) : Space := ∑ i, (1/5:ℝ) • P i

private lemma deep_coordinates {a b u x y : ℝ} (a0 : 0 ≤ a ∧ a ≤ 1) (b0 : 0 ≤ b ∧ b ≤ 1)
    (u0 : |u| ≤ 1) (h : 1/260 ≤ x) (v : 1/530 ≤ |y|)
    (p q r : ℝ) (px : |p| ≤ 1/1000000) (qx : |q| ≤ 1/1000000) (rx : |r| ≤ 1/1000000)
    :
    ∃ i j k : ℝ,
      |i| ≤ 138591/1000000 ∧ |i+j+k| ≤ 138591/1000000 ∧ |j| ≤ 138060/1000000 ∧ |k| ≤ 530/1000000 ∧
        p = i + a*j + b*k ∧ q = x*j + u*k ∧ r = y*k := by
  have yp : 0 < |y| := by linarith
  have xp : 0 < x := by linarith
  let k := r/y
  have kk : |k| ≤ 530/1000000 := by
    rw [show k=r/y from rfl,abs_div,div_le_iff₀ yp];linarith
  let j := (q-u*k)/x
  have jj : |j| ≤ 138060/1000000 := by
    have uk := mul_le_mul u0 kk (abs_nonneg _) zero_le_one
    rw [show j=(q-u*k)/x from rfl,abs_div,abs_of_pos xp,div_le_iff₀ xp]
    exact (abs_sub _ _).trans (by rw [abs_mul];linarith)
  have control (s : ℝ) (ls : |s| ≤ 1) (t : ℝ) (lt : |t| ≤ 1) :
      |p+s*j+t*k| ≤ 138591/1000000 := by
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

private theorem placement {X Y Z : Rod.Data} (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0) (z2 : Z 2=0)
    (h : 1/260 ≤ Y 2) (zz : ∃ i, 1/530 ≤ |Z i|)
    (d : ∀ i j, dist (Flat.geom X Y Z i) (Flat.geom X Y Z j) ≤ 1) :
    closedBall (centroid (Flat.geom X Y Z)) (1/1000000) ⊆ hull (Flat.geom X Y Z) := by
  obtain ⟨l,m⟩ := zz
  have bound (i : Vertex) : (0 ≤ X i ∧ X i ≤ 1) ∧ |Y i| ≤ 1 := by
    have left := pow_le_pow_left₀ dist_nonneg (d i 0) 2
    have right := pow_le_pow_left₀ dist_nonneg (d i 1) 2
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at left right
    simp only [Real.dist_eq,sq_abs] at left right
    norm_num [Flat.geom,x0,x1,y0,y1,z0,z1] at left right
    rw [abs_le]
    split_ands <;> nlinarith only [left,right,sq_nonneg (Z i),sq_nonneg (Y i),sq_nonneg (X i)]
  let P := Flat.geom X Y Z
  intro v hv
  let c := centroid P
  have b (i : Fin 3) : |v i-c i| ≤ 1/1000000 := by
    rw [mem_closedBall,dist_eq_norm] at hv
    have u := (v-c).norm_apply_le i
    rw [Real.norm_eq_abs] at u
    exact u.trans hv
  obtain ⟨i,j,k,mi,ms,mj,mk,e,f,r⟩ := deep_coordinates (bound 2).1 (bound l).1
    (bound l).2 h m _ _ _ (b 0) (b 1) (b 2)
  have disj : l=3 ∨ l=4 := by
    fin_cases l
    · norm_num [z0] at m
    · norm_num [z1] at m
    · norm_num [z2] at m
    · exact Or.inl rfl
    · exact Or.inr rfl
  let u : Vertex → ℝ := ![-(i+j+k),i,j,if l=3 then k else 0,if l=4 then k else 0]
  have tot : ∑ a,u a = 0 := by
    rcases disj with q|q <;> simp [u,q,Fin.sum_univ_five] <;> ring
  have lo (a : Vertex) : -(1/5) ≤ u a := by
    rw [abs_le] at mi ms mj mk
    fin_cases a <;> simp [u]
    all_goals try split_ifs
    all_goals linarith
  have rep : ∑ a, u a • P a = v-c := by
    ext a
    rw [PiLp.sub_apply]
    rcases disj with q|q <;> subst l <;> fin_cases a <;>
      norm_num [u,P,Flat.geom,Fin.sum_univ_five,x0,x1,y0,y1,z0,z1,z2] at e f r ⊢ <;>
      linarith only [e,f,r]
  let weights := fun a => 1/5+u a
  have sum : ∑ a,weights a = 1 := by
    simp only [weights,Finset.sum_add_distrib,tot,Finset.sum_const,Finset.card_univ]
    norm_num [Vertex]
  have nn : ∀ a ∈ Finset.univ, 0 ≤ weights a := by
    intro a _
    unfold weights
    linarith only [lo a]
  have q : (∑ a, weights a • P a) = v := by
    simp only [weights,add_smul,Finset.sum_add_distrib,rep]
    change c+(v-c)=v
    abel
  rw [←q]
  exact (convex_convexHull ℝ _).sum_mem nn sum (fun a _ => subset_convexHull _ _ (Set.mem_range_self a))

theorem centered {x : Cells.E} (h : x ∈ core) :
    closedBall (centroid (Cells.geom x)) (1/1000000) ⊆ hull (Cells.geom x) := by
  obtain ⟨_,m,v,d⟩ := h
  rw [Cells.geom_eq] at d ⊢
  exact placement rfl rfl rfl rfl rfl rfl rfl m v d

theorem ball {x : Cells.E} (h : x ∈ core) :
    ∃ c : Space, closedBall c (1/1000000) ⊆ hull (Cells.geom x) :=
  ⟨_,centered h⟩

theorem genuine {x : Cells.E} (h : x ∈ core) : Full (Cells.geom x) :=
  ⟨_,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/1000000)) (centered h))⟩

#print axioms compact
#print axioms centered
#print axioms ball
#print axioms genuine
end Five.Box7
