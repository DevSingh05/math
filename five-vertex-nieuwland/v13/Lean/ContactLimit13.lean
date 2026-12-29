import AllViews13
/-! Lift each projected vertex to the original host. The first lift
encodes the translation, giving compact data at the true supremum. -/
noncomputable section
namespace Five.Contact13
open Tetra Tetra.Expansion FourVertex Metric Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 30000
abbrev Pair := Space × Space
abbrev Data := ℝ × Pair × Pair × Solid

def frames := {u : Pair | Ortho2 u.1 u.2}
lemma cp : IsCompact frames := by
  apply ((isCompact_closedBall (0:Space) 1).prod (isCompact_closedBall (0:Space) 1)).of_isClosed_subset
  · unfold frames Ortho2
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_eq <;> fun_prop
  rintro ⟨x,y⟩ ⟨a,b,_⟩
  simp only [real_inner_self_eq_norm_sq] at a b
  change ‖x‖^2=1 at a
  change ‖y‖^2=1 at b
  exact ⟨by rw [mem_closedBall,dist_zero_right];nlinarith [norm_nonneg x],
         by rw [mem_closedBall,dist_zero_right];nlinarith [norm_nonneg y]⟩

def pos (u : Pair) (v : Space) := shot u.1 u.2 v
def cond (P : Solid) (z : Data) :=
  ∀ i, z.1 • (pos z.2.2.1 (P i) - pos z.2.2.1 (P 0)) =
       pos z.2.1 (z.2.2.2 i) - pos z.2.1 (z.2.2.2 0)
def domain (P : Solid) := (Icc 0 (number (hull P)) ×ˢ
    (frames ×ˢ (frames ×ˢ {v : Solid | ∀ i, v i ∈ hull P}))) ∩ {z | cond P z}

lemma compact (P : Solid) : IsCompact (domain P) := by
  have k : IsCompact {v : Solid | ∀ i, v i ∈ hull P} :=
    isCompact_pi_infinite (s:=fun _ : Vertex => hull P)
      (fun _ => (Set.finite_range P).isCompact_convexHull ℝ)
  apply (isCompact_Icc.prod (cp.prod (cp.prod k))).inter_right
  unfold cond pos shot
  simp only [Set.ofPred_forall]
  apply isClosed_iInter;intro i
  apply isClosed_eq <;> fun_prop

lemma lift_point (P : Solid) (a b : Space) {x : Plane} (h : x ∈ panel P a b) :
    ∃ q ∈ hull P, shot a b q=x := by
  let m : Space →ₗ[ℝ] Plane := (innerₗ Space a).prod (innerₗ Space b)
  have t : x ∈ m '' hull P := by
    rw [hull,LinearMap.image_convexHull,←Set.range_comp];exact h
  exact t

lemma lifted {P : Solid} (f : Meter.Full P) {s : ℝ} (h : passes (hull P) s) :
    s ∈ Prod.fst '' domain P := by
  obtain ⟨a,b,c,d,x,y,_,_,_,_,u,v,g⟩ := Box7.rational_fit h
  choose Q m e using fun i => lift_point P a b (Box7.inside_of_signs (g i))
  refine ⟨(s,(a,b),(c,d),Q),⟨⟨⟨h.1.le,le_csSup (bdd f) h⟩,u,v,m⟩,?_⟩,rfl⟩
  intro i
  change s • (shot c d (P i)-shot c d (P 0)) = shot a b (Q i) - shot a b (Q 0)
  rw [e i,e 0,smul_sub,add_sub_add_right_eq_sub]

lemma attain (P : Solid) (f : Meter.Full P) : Witness P (number (hull P)) := by
  obtain ⟨z,h,u⟩ := (compact P).exists_isMaxOn
    (show (domain P).Nonempty from by
      obtain ⟨g,k,_⟩ := lifted f (Open.unit f)
      exact ⟨g,k⟩) continuous_fst.continuousOn
  have sup : number (hull P) ≤ z.1 := by
    apply csSup_le (show {s | passes (hull P) s}.Nonempty from ⟨1,Open.unit f⟩)
    intro s hs
    obtain ⟨t,g,rfl⟩ := lifted f hs
    exact u g
  obtain ⟨s,⟨a,b⟩,⟨c,d⟩,Q⟩ := z
  obtain ⟨⟨⟨_,v⟩,k,l,m⟩,e⟩ := h
  change number (hull P) ≤ s at sup
  rw [le_antisymm sup v]
  refine ⟨a,b,c,d,shot a b (Q 0)-s • shot c d (P 0),k,l,?_⟩
  intro i
  have g : s • (shot c d (P i)-shot c d (P 0))=shot a b (Q i)-shot a b (Q 0) := e i
  rw [smul_sub] at g
  rw [show s • shot c d (P i)+(shot a b (Q 0)-s • shot c d (P 0))=shot a b (Q i) by
    rw [←sub_add_cancel (shot a b (Q i)) (shot a b (Q 0)),←g];abel]
  exact Swivel.shot_hull P a b _ (m i)
#print axioms attain
end Five.Contact13
