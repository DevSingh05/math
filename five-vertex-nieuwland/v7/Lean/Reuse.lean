import Library
noncomputable section
namespace Five.Box7
open Tetra FourVertex Meter Cells Filter Set Metric Passage5
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

theorem menu (h : Sharp) :
    ∃ (t : ℝ) (r : ℚ) (L : List RCard), 0<t ∧ Origin.scale+13000*t < (r:ℝ) ∧
      ∀ x ∈ outside t, ∃ c ∈ L, x ∈ field c r := by
  classical
  obtain ⟨t,r,p,a,b⟩ := at_scale h
  have sub : outside t ⊆ ⋃ c : RCard, field c r := fun x z => mem_iUnion.mpr (get_field (b x z))
  obtain ⟨S,q⟩ := (compact_outside t).elim_finite_subcover _ (open_field r) sub
  refine ⟨t,r,S.toList,p,a,?_⟩
  intro x m
  obtain ⟨v,o⟩ := mem_iUnion.mp (q m)
  obtain ⟨l,k⟩ := mem_iUnion.mp o
  exact ⟨v,Finset.mem_toList.mpr l,k⟩

lemma monotone_screen {x : Cells.E} {u t : ℝ} (p : u ≤ t) (m : screen x u) : screen x t := by
  obtain ⟨a,⟨i,b⟩,g⟩ := m
  exact ⟨by linarith,⟨i,by linarith⟩,fun j k => by linarith only [g j k,p]⟩

theorem reuse {t : ℝ} {r : ℚ} {L : List RCard}
    (lib : ∀ x ∈ outside t, ∃ c ∈ L, x ∈ field c r)
    {n : ℕ} (p : (0:ℝ)<n) (u : 1/(n:ℝ) ≤ t) : accept n r L = true := by
  classical
  apply accept_iff.mpr
  intro q b y
  have z := monotone_screen u ((screenQ_iff n q).mp y)
  by_cases near : localBox 0.00196 (geom (grid n q))
  · exact Or.inl (localQ_of near)
  have m : grid n q ∈ outside t :=
    ⟨⟨by rw [mem_closedBall,dist_zero_right]; exact rounded_norm p b,z⟩,near⟩
  obtain ⟨c,h,j,k,f⟩ := lib _ m
  exact Or.inr ⟨c,h,(check_iff _ _ _ _).mpr ⟨j,k,fun i => signs_of_positive (f i)⟩⟩

theorem rational_sound {n : ℕ} (hn : 8700000 ≤ (n:ℝ)) {r : ℚ} {L : List RCard}
    (big : Origin.scale+13000*(1/(n:ℝ)) < (r:ℝ)) (a : accept n r L = true) : Sharp := by
  intro P full
  rcases lt_or_ge Origin.scale (number (hull P)) with gt|low
  · exact ⟨gt.le,fun bad => (gt.not_ge bad).elim⟩
  have sm : number (hull P) < 1.0073 := by linarith only [low,endpoints.2]
  obtain ⟨x,k,eq,back,b⟩ := normalize_deep full sm
  have pos : 0 < (n:ℝ) := by linarith
  have p : 0 < 1/(n:ℝ) := by positivity
  have u : 1/(n:ℝ) ≤ 1/8700000 := one_div_le_one_div_of_le (by norm_num) hn
  obtain ⟨q,g,s,d⟩ := rounded_core k pos
  rcases accept_iff.mp a q g ((screenQ_iff _ _).mpr s) with near|⟨c,_,ok⟩
  · have dist0 : dist (geom (grid n q)) (geom x) < 0.0000001 := by linarith only [d,u]
    obtain ⟨a,c⟩ := ring_stable _ _ dist0 (localQ_to near)
    exact ⟨a.trans_eq eq,fun le => back (c (eq.trans_le le))⟩
  · have ps : 0 < Origin.scale+13000*(1/(n:ℝ)) := by linarith only [endpoints.1,p]
    have vp : 0 < 6090*(1/(n:ℝ)) := by positivity
    have lt : 6090*(1/(n:ℝ)) < 1 := by linarith only [u]
    obtain ⟨l,_⟩ := Bracket.persist vp lt (Metric.ball_subset_closedBall.trans b)
      (Q:=geom (grid n q)) (by linarith only [d])
    have fq := Bracket.inflate (sub_pos.mpr lt) (genuine k) l
    have rgt := lower fq (ps.trans big) (of_card ok)
    have fit := Uniform.passes_below fq ps (big.trans_le rgt)
    exact (from_remote (genuine k) b p u d fit).not_ge (eq.trans_le low) |>.elim
#print axioms menu
#print axioms reuse
#print axioms rational_sound
end Five.Box7
