import Chord12Energy
/-! Select a chord using angular separation on the active set alone.
This refines the earlier planar waist argument. -/
noncomputable section
namespace Five.Chord12
open Tetra FourVertex Metric Real
open Swivel (G X Y V norm2 nx longitudinal along axis base_member slack)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def rate (a b m : ℝ) := √((m/15)^2*(1+norm2 a b)/norm2 a b)
structure Regular (P : Solid) (I : Finset Vertex) (c : Space) (a b m : ℝ) : Prop where
  ball : ∃ δ : ℝ, 0 < δ ∧ closedBall c δ ⊆ hull P
  nonempty : I.Nonempty
  close : ∀ i ∈ I, P i 2 = 0
  outside : ∀ i ∉ I, ∃ t : ℝ, P i - t • G a b ∈ interior (hull P)
  mpositive : 0 < m
  msmall : m ≤ 1/1000
  big : m^2/4 ≤ norm2 a b
  slope : ∀ i ∈ I, ∀ j ∈ I, let x := ⟪X a b, P i - P j⟫
                 let y := ⟪Y a b, P i - P j⟫
                 rate a b m * |x| ≤ |y| ∧ rate a b m * |y| ≤ |x|


lemma kpos {P A c a b m} (r : Regular P A c a b m) : 0 < norm2 a b :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos r.mpositive) (by norm_num)) r.big

lemma rpos {P A c a b m} (r : Regular P A c a b m) : 0 < rate a b m := by
  have := kpos r
  have := r.mpositive
  unfold rate;positivity

lemma balance {P A c a b m} (r : Regular P A c a b m) :
    rate a b m ^ 2 * slack a b = (m/15)^2 := by
  have := kpos r
  unfold rate slack
  rw [sq_sqrt (by positivity)]
  field_simp

lemma vanish {P : Solid} {I : Finset Vertex} {c : Space} {a b m : ℝ}
    (r : Regular P I c a b m) (f : Space →ₗ[ℝ] ℝ) (v : f (G a b)=0)
    {d : ℝ} (h : ∀ i ∈ I, f (P i) ≤ d) : ∀ p ∈ hull P, f p ≤ d := by
  obtain ⟨k,_,w⟩ := Finset.exists_max_image Finset.univ (fun i => f (P i)) Finset.univ_nonempty
  have sup : hull P ⊆ {p | f p ≤ f (P k)} :=
    convexHull_min (Set.range_subset_iff.mpr (fun i => w i (Finset.mem_univ i)))
      (convex_halfSpace_le f.isLinear _)
  suffices f (P k) ≤ d from fun p hp => le_trans (sup hp) this
  by_cases k0 : k ∈ I
  · exact h k k0
  obtain ⟨t,ht⟩ := r.outside k k0
  obtain ⟨i,hi⟩ := r.nonempty
  by_contra! bad
  let z := P k - t • G a b
  have eq : f z = f (P k) := by rw [show z = _ from rfl,map_sub,map_smul,v,smul_zero,sub_zero]
  let D := P k - P i
  have pos : 0 < f D := by rw [show D = _ from rfl,map_sub];linarith only [bad,h i hi]
  have ct : Continuous (fun u : ℝ => z+u • D) := by fun_prop
  have o : (0:ℝ) ∈ (fun u : ℝ => z+u • D) ⁻¹' interior (hull P) := by
    simpa [z] using ht
  obtain ⟨δ,p,u⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage ct) _ o
  have hp : f (z+(δ/2) • D) ≤ f (P k) :=
    sup (interior_subset (u (show δ/2 ∈ Metric.ball (0:ℝ) δ from by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)];linarith)))
  rw [map_add,map_smul,smul_eq_mul,eq] at hp
  linarith only [hp,mul_pos (half_pos p) pos]

structure Chord (P : Solid) (A : Finset Vertex) (a b m γ : ℝ) (w z : Space) (L H : ℝ) : Prop where
  low : z ∈ hull P
  high : z+w ∈ hull P
  alongX : ⟪X a b,w⟫ = L
  alongY : ⟪Y a b,w⟫ = H
  len : 0 < L
  tilt : |γ| = rate a b m
  transverse : rate a b m*L ≤ |H|
  gain : γ*H = rate a b m * |H|
  projection : ∀ i ∈ A, 0 ≤ longitudinal a b γ (P i-z) ∧
      longitudinal a b γ (P i-z) ≤ L-γ*H

variable {P : Solid} {A : Finset Vertex} {c : Space} {a b m : ℝ}

theorem width (r : Regular P A c a b m)
    {p q : Space} (lo : ∀ i ∈ A, ⟪X a b,p⟫ ≤ ⟪X a b,P i⟫)
    (hi : ∀ i ∈ A, ⟪X a b,P i⟫ ≤ ⟪X a b,q⟫) :
    0 < ⟪X a b,q-p⟫ := by
  obtain ⟨δ,dp,ball⟩ := r.ball
  let f : Space →ₗ[ℝ] ℝ := innerₗ Space (X a b)
  have upper : ∀ v ∈ hull P, ⟪X a b,v⟫ ≤ ⟪X a b,q⟫ :=
    vanish r f (axis a b) hi
  have lower : ∀ v ∈ hull P, ⟪X a b,p⟫ ≤ ⟪X a b,v⟫ := by
    have z : (-f) (G a b) = 0 := neg_eq_zero.mpr (axis a b)
    have k := vanish r (-f) z (d:= - ⟪X a b,p⟫)
      (fun i h => neg_le_neg (lo i h))
    intro v hv
    exact neg_le_neg_iff.mp (k v hv)
  let x := X a b
  have L : m/2 ≤ ‖x‖ := by
    have k : (m/2)^2 ≤ ‖x‖^2 := by
      unfold x; rw [nx]; linarith only [r.big]
    exact le_of_sq_le_sq k (norm_nonneg _)
  have u : 0 < ‖x‖ := lt_of_lt_of_le (by linarith only [r.mpositive]) L
  let t : ℝ := δ/‖x‖
  have pt : 0 < t := by unfold t;positivity
  have ht : t*‖x‖ = δ := div_mul_cancel₀ _ u.ne'
  have z : c + t • x ∈ closedBall c (δ) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg pt.le,ht]
  have h := upper (c + t • x) (ball z)
  have j := lower c (ball (mem_closedBall_self dp.le))
  change ⟪x,c + t • x⟫ ≤ ⟪x,q⟫ at h
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    sq,←mul_assoc,ht] at h
  change ⟪x,p⟫ ≤ ⟪x,c⟫ at j
  change 0 < ⟪x,q-p⟫
  rw [inner_sub_right];linarith only [h,j,mul_pos dp u]

lemma project {γ : ℝ} (r : Regular P A c a b m) (t : |γ| = rate a b m)
    {i j : Vertex} (hi : i ∈ A) (hj : j ∈ A) (h : ⟪X a b,P i⟫ ≤ ⟪X a b,P j⟫) :
    0 ≤ longitudinal a b γ (P j-P i) := by
  have l : 0 ≤ ⟪X a b,P j-P i⟫ := by rw [inner_sub_right]; exact sub_nonneg.mpr h
  have q := (r.slope j hj i hi).2
  rw [abs_of_nonneg l] at q
  have k := le_abs_self (γ*⟪Y a b,P j-P i⟫)
  rw [abs_mul,t] at k
  rw [along]
  linarith only [l,q,k]

theorem chooseChord (r : Regular P A c a b m) :
    ∃ γ w z L H, Chord P A a b m γ w z L H := by
  obtain ⟨i,hi,lo⟩ := Finset.exists_min_image A (fun i => ⟪X a b,P i⟫) r.nonempty
  obtain ⟨j,hj,up⟩ := Finset.exists_max_image A (fun i => ⟪X a b,P i⟫) r.nonempty
  let w := P j-P i
  let L := ⟪X a b,w⟫
  let H := ⟪Y a b,w⟫
  have rt := rpos r
  have wl : 0 < L := width r lo up
  have pl := wl.le
  have h := (r.slope j hj i hi).1
  change rate a b m * |L| ≤ |H| at h
  rw [abs_of_nonneg pl] at h
  let γ := if 0 ≤ H then rate a b m else -(rate a b m)
  have tg : |γ| = rate a b m := by
    unfold γ; split <;> simp [abs_of_pos rt]
  have ht : γ*H = rate a b m * |H| := by
    unfold γ
    split
    next pos => rw [abs_of_nonneg pos]
    next neg => rw [abs_of_neg (by linarith)];ring
  refine ⟨γ,w,P i,L,H,base_member P i,?_,rfl,rfl,wl,tg,h,ht,?_⟩
  · rw [show P i+w=P j from add_sub_cancel _ _];exact base_member P j
  · intro k hk
    refine ⟨project r tg hi hk (lo k hk),?_⟩
    have t := project r tg hk hj (up k hk)
    have eq : longitudinal a b γ (P j-P i) = L-γ*H := rfl
    rw [map_sub] at t eq ⊢
    linarith only [t,eq]

#print axioms chooseChord
end Five.Chord12
