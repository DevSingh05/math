import Chord12Orient
import Chord12Gain

noncomputable section
namespace Five.Chord12
open Tetra Metric FourVertex Radon5
open Radial (one_far short full)
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000
variable {P : Solid} {c : Space} {r : Data} {i j : Vertex}

def target : ℝ := 1 + 1/10^28
def rho : ℝ := 18/10^11

lemma waist_card : ∀ i j, (Thick.waist i j).card ≤ 4 := by decide +kernel
lemma small_card : ∀ i : Vertex, (Finset.univ.erase i).card ≤ 4 := by decide +kernel

theorem crossing (m : ∀ i, ‖P i‖ ≤ 1) (dP : ∀ k l, dist (P k) (P l) ≤ 1)
    (b : Anchored P) (h : Relation P r) (minr : ∀ k, rho ≤ |r k|) (ne : i ≠ j)
    (a : 0 < r i) (d : 0 < r j) (sg : ∀ k, k ≠ i → k ≠ j → r k ≤ 0)
    (flat : ∀ k, k ≠ i → k ≠ j → P k 2 = 0) :
    target < number (hull P) := by
  obtain ⟨sum,eq⟩ := center_formula h ne a d sg
  have z := Thick.zsum ne h flat
  obtain ⟨v,inside⟩ := b.1
  have leap := Thick.wide ((Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/10^6 ≤ 1/934)).trans inside) a d flat z
  obtain ⟨u,_,_,_,_⟩ := Thick.ray_spec (m i) (m j) leap
  have nz : P i 2-P j 2 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/2000000).trans_le leap)
  let t := rho/467
  have pos : 0 < t := by norm_num [t,rho]
  have fix : closedBall (center P r) t ⊆ hull P :=
    b.2 (fun k => |r k|) h.norm t pos (fun k => by unfold t;linarith only [minr k])
  suffices s : Swivel.Setup P (Thick.waist i j) (Thick.ray (P i-P j)) t from
    lt_trans (by norm_num [target,t,rho] : target < 1+t^2/1360)
      (escape (full pos fix) s pos (by norm_num [t,rho]) (waist_card i j))
  refine ⟨Thick.inhabited i j,u,?_,?_⟩
  · intro k hk
    obtain ⟨s,w⟩ := (Finset.mem_filter.mp hk).2
    exact flat k s w
  · intro k hk
    have e : P k - P k 2 • Thick.ray (P i-P j) = center P r := by
      rw [Thick.ray,PiLp.sub_apply,smul_smul,eq]
      by_cases x : k=i
      · have rel : P i 2 * (P i 2 - P j 2)⁻¹ = 2*r j := by
          rw [←div_eq_mul_inv,div_eq_iff nz]
          linear_combination 2*z - P i 2 * sum
        rw [x,rel,smul_sub,show 2*r i=1-2*r j by linarith,sub_smul,one_smul];abel
      · have y : k=j := by
          by_contra y;exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k,x,y⟩)
        have rel : P j 2 * (P i 2 - P j 2)⁻¹ = -(2*r i) := by
          rw [←div_eq_mul_inv,div_eq_iff nz]
          linear_combination 2*z - P j 2 * sum
        rw [y,rel,neg_smul,smul_sub,show 2*r j=1-2*r i by linarith,sub_smul,one_smul];abel
    rw [←e] at fix
    exact ⟨_,short dP pos u _ fix,fix⟩
lemma flattened (dP : ∀ k l, dist (P k) (P l) ≤ 1)
    (b : closedBall c (1/1000) ⊆ hull P) (flat : ∀ k, k ≠ j → P k 2 = 0) :
    target*(1+4.02*rho) < number (hull P) := by
  have p : (0:ℝ)<1/1000 := by norm_num
  have far := one_far ((closedBall_subset_closedBall (by norm_num : (9:ℝ)/70000 ≤ 1/1000)).trans b) (j:=j) (by intro k hk; rw [flat k hk,abs_zero];norm_num)
  have nz : (P j-c) 2 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/2000000).trans_le far)
  let g := Thick.ray (P j-c)
  have u : g 2 = 1 := inv_mul_cancel₀ nz
  have a : Swivel.Setup P (Finset.univ.erase j) g (1/1000) := by
    refine ⟨?_,u,fun i h => flat i (Finset.mem_erase.mp h).1,?_⟩
    · obtain ⟨k,h⟩ := (show ∀ j : Vertex, ∃ k : Vertex, k≠j by decide +kernel) j
      exact ⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
    · intro i no
      have e : i=j := by simpa using no
      subst i
      have F : P j - ((P j-c) 2) • g = c := by
        rw [show g=((P j-c) 2)⁻¹ • (P j-c) from rfl,smul_inv_smul₀ nz,sub_sub_cancel]
      have h : closedBall (P j-((P j-c) 2) • g) (1/1000) ⊆ hull P := by rw [F];exact b
      exact ⟨_,short dP p u _ h,h⟩
  exact lt_trans (by norm_num [target,rho] : target*(1+4.02*rho) < 1+(1/1000)^2/1360)
    (escape (full p b) a p (by norm_num) (small_card j))

#print axioms crossing
#print axioms flattened
end Five.Chord12
