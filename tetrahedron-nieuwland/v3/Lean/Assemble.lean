import RightSummary
import LocalJoin
import SharperThin
noncomputable section
namespace Tetra
open Real Spike
set_option maxHeartbeats 2000000

theorem spike_local : localClaim := by
  intro m E ge d
  rcases lt_or_ge M m with h|h
  · exact left_branch ge d h
  · exact right_branch ge d h

theorem reach_narrow (e : Edges) (good : Good e) (ab : e 0 1 = 1)
    (large : ∀ i j, e i j ≤ 1) (low : Far.Narrow e) : Fits e (16/15) := by
  rcases le_total (ht e 3) (ht e 2) with h|h
  · obtain ⟨_,realized,_⟩ := id good
    exact oriented_sharper_lt good.data ab (possible realized) large (low 2 (.inl rfl)) h
  · let σ : Equiv.Perm I := Equiv.swap 2 3
    obtain ⟨_,realized,_⟩ := good.perm σ
    exact reorder (σ := σ) (oriented_sharper_lt (good.perm σ).data ab (possible realized)
      (fun _ _ => large _ _) (low 3 (.inr rfl)) h)

theorem normal_bound (htree : ∀ c ∈ Far.roots, Far.Valid c)
    (e : Edges) (g : Good e) (a : ℝ) (pa : 0 ≤ a) (la : a ≤ 1)
    (ab : e 0 1 = 1) (b : Band e a) (low : ∃ i j, i ≠ j ∧ e i j = a^2) :
    ∃ s, target a ≤ s ∧ Fits e s ∧ (a < 1 → s ≤ target a → atPeak e) := by
  have big : C < 51731/1000000 := by linarith [precise]
  rcases le_or_gt (98/100 : ℝ) a with h|h
  · obtain ⟨s,lower,fit⟩ := reach_near e g.data a h la ab b low
    have k : C < 1/10 := by linarith only [big]
    unfold target
    refine ⟨s,?_,fit,fun lt le => ?_⟩
    · linarith only [lower,mul_le_mul_of_nonneg_right k.le (sub_nonneg.mpr la)]
    · linarith only [lower,le,mul_lt_mul_of_pos_right k (sub_pos.mpr lt)]
  obtain ⟨σ,hAB,ha,hb,hc⟩ := cross_first e g.data ab
  let f := ordered e σ
  have good : Good f := g.perm σ
  have band : Band f a := b.perm σ
  have hi := normalized_sides f good.data a band
  have up := fun i j => (hi i j).2
  have mn := min_after_cross f good.data hAB ha hb hc (a^2) up
    (shifted_min _ σ low) (fun i j n => (band i j n).1)
  have short : f 0 2 ≤ 2401/2500 ∨ f 2 3 ≤ 2401/2500 :=
    mn.imp (fun eq => by nlinarith) (fun eq => by nlinarith)
  have cover := far_interpolate htree f good.data hAB hi short ha hb hc a pa mn
  have gap : target a < (1014612:ℝ)/1000000 + (1-a)*51731/1000000 := by
    unfold target
    linarith only [goal_interval.2,mul_le_mul_of_nonneg_right big.le (sub_nonneg.mpr la)]
  suffices Attains f a by
    obtain ⟨s,fit,k,tight⟩ := unorder (σ:=σ) (E:=e) this
    exact ⟨s,k,fit,fun _ => tight⟩
  obtain ⟨P,realized,indep⟩ := id good
  rcases cover with flat|bad|⟨k,pk,charge,expand⟩|patch
  · refine ⟨16/15,reach_narrow f good hAB up flat,?_,fun le => ?_⟩
    · linarith only [gap,pa]
    · linarith only [gap,pa,le]
  · exact (possible realized bad).elim
  · obtain ⟨s,hs,fit⟩ := affine_fit_strict realized indep pk expand
    exact ⟨s,fit,by linarith only [gap,charge,hs],fun le => by linarith only [gap,charge,hs,le]⟩
  · exact from_patch spike_local good hAB pa band mn patch

#print axioms normal_bound
def pairs : Finset (I × I) := Finset.univ.filter (fun p => p.1 ≠ p.2)
theorem pairs_ne : pairs.Nonempty := ⟨(0,1),by decide⟩
def lengths (P : I → Space) := pairs.image (fun p => dist (P p.1) (P p.2))
theorem lens_ne (P : I → Space) : (lengths P).Nonempty := pairs_ne.image _
def shortest (P : I → Space) := (lengths P).min' (lens_ne P)
def longest (P : I → Space) := (lengths P).max' (lens_ne P)
def bound (P : I → Space) : ℝ := target (shortest P/longest P)

theorem realized_length {P : I → Space} {d : ℝ} (h : d ∈ lengths P) :
    ∃ i j, i ≠ j ∧ dist (P i) (P j) = d := by
  obtain ⟨⟨i,j⟩,g,k⟩ := Finset.mem_image.mp h
  exact ⟨i,j,(Finset.mem_filter.mp g).2,k⟩

theorem lengths_bound {P : I → Space} {i j : I} (ne : i ≠ j) :
    shortest P ≤ dist (P i) (P j) ∧ dist (P i) (P j) ≤ longest P := by
  have h : dist (P i) (P j) ∈ lengths P :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩
  exact ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩

theorem min_real (P : I → Space) : ∃ i j, i ≠ j ∧ dist (P i) (P j) = shortest P :=
  realized_length (P:=P) (Finset.min'_mem _ (lens_ne P))

theorem max_real (P : I → Space) : ∃ i j, i ≠ j ∧ dist (P i) (P j) = longest P :=
  realized_length (P:=P) (Finset.max'_mem _ (lens_ne P))

attribute [irreducible] shortest longest

theorem lengths_pos {P : I → Space} (hp : AffineIndependent ℝ P) :
    0 < shortest P ∧ shortest P ≤ longest P := by
  obtain ⟨i,j,n,h⟩ := min_real P
  exact ⟨(dist_pos.mpr (hp.injective.ne n)).trans_eq h, h.ge.trans (lengths_bound (P:=P) n).2⟩

theorem bound_ge {P : I → Space} (hp : AffineIndependent ℝ P) : goal ≤ bound P := by
  obtain ⟨p,l⟩ := lengths_pos hp
  have := (div_le_one (p.trans_le l)).mpr l
  unfold bound target
  exact le_add_of_nonneg_right (mul_nonneg (by linarith [precise]) (sub_nonneg.mpr this))

def normalized (P : I → Space) : Edges :=
  fun i j => (dist (P i) (P j)/longest P)^2

theorem assemble (htree : ∀ c ∈ Far.roots, Far.Valid c)
    (P : I → Space) (hp : AffineIndependent ℝ P) :
    ∃ s, bound P ≤ s ∧ Fits (eucl P) s ∧
      (shortest P < longest P → s ≤ bound P → atPeak (normalized P)) := by
  obtain ⟨p,l⟩ := lengths_pos hp
  let d := longest P
  have d0 : 0 < d := p.trans_le l
  let a := shortest P/d
  have pa : 0 ≤ a := (div_pos p d0).le
  have la : a ≤ 1 := (div_le_one d0).mpr l
  let e : Edges := fun i j => (dist (P i) (P j)/d)^2
  have eg : Good e := norm_good hp d d0
  have b : Band e a := by
    intro i j n
    obtain ⟨lt,gt⟩ := lengths_bound (P:=P) n
    have al : a ≤ dist (P i) (P j)/d := div_le_div_of_nonneg_right lt d0.le
    have ah : dist (P i) (P j)/d ≤ 1 := (div_le_one d0).mpr gt
    exact ⟨pow_le_pow_left₀ pa al _,by unfold e; nlinarith only [ah,pa,al]⟩
  obtain ⟨i,j,ne,eq⟩ := max_real P
  obtain ⟨σ,u,v⟩ := edge_first ne
  have ab : ordered e σ 0 1 = 1 := by
    change (dist (P (σ 0)) (P (σ 1)) / d)^2 = 1
    rw [u,v,show dist (P i) (P j) = d from eq,div_self d0.ne',one_pow]
  obtain ⟨k,m,neq,leq⟩ := min_real P
  have small : e k m = a^2 := by
    change (dist (P k) (P m)/d)^2 = _
    rw [show dist (P k) (P m) = shortest P from leq]
  obtain ⟨s,hs,cert,tight⟩ := normal_bound htree _ (eg.perm σ) a pa la ab (b.perm σ)
    (shifted_min _ σ ⟨k,m,neq,small⟩)
  have scaled := rescale (d:=d) (reorder cert)
  have ee : (fun i j => d^2 * e i j) = eucl P := by
    funext i j; unfold e eucl
    field_simp
  refine ⟨s,hs,ee ▸ scaled,?_⟩
  intro small le
  obtain ⟨τ,row⟩ := tight ((div_lt_one d0).mpr small) le
  exact ⟨τ.trans σ,row⟩
end Tetra
