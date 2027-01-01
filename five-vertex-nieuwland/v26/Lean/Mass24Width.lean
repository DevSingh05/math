import Mass24Frame

/-! An arbitrary pair of viewing frames imposes upper and lower constraints
on the mass placed on the two poles. -/
noncomputable section
namespace Five.Mass24Limit
open Tetra Real FourVertex Tetra.Expansion Oblique14
open Center23 (unit shadow normal linear reduced)
open Center24 (Near central)
open Chord15 (base)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 7600000
set_option maxRecDepth 30000
variable {a h x y u p q v s L H δ M : ℝ} {P : Solid}
variable {A B C D : Space} {z t : Plane} {l w : Vertex → ℝ}

theorem small (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w) :
    ∃ i, l i<0.27705 := by
  by_contra! mass
  let P := family a h x y u p q v
  obtain ⟨z,n,f⟩ := Center23.perp (⟪A,P 3⟫-⟪A,P 4⟫) (⟪B,P 3⟫-⟪B,P 4⟫)
  let F := shadow P A B z
  have same : F 3=F 4 := by
    unfold F Center23.shadow pay shot
    linarith only [f]
  obtain ⟨L,U,band,k⟩ := full_width m ab n (δ:=1.0001) le_rfl (Or.inr same)
  change ∀ i, L≤F i ∧ F i≤U at band
  have b := wide (t:=t) (L:=(1-0.27705)*L+0.27705*F 3)
    (H:=(1-0.27705)*U+0.27705*F 3) m cd n large (by
      intro i
      obtain ⟨r,sub,_,_,li,id⟩ := read g z i
      obtain ⟨l0,u0⟩ := sub L U (fun j _ => band j)
      rw [id]
      change _ ≤ (1-l i)*r+(l i-w i)*F 3+w i*F 4 ∧ (1-l i)*r+(l i-w i)*F 3+w i*F 4 ≤ _
      rw [←same]
      constructor
      · linarith only [mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr li),
          mul_nonneg (sub_nonneg.mpr (mass i)) (sub_nonneg.mpr (band 3).1)]
      linarith only [mul_le_mul_of_nonneg_left u0 (sub_nonneg.mpr li),
        mul_nonneg (sub_nonneg.mpr (mass i)) (sub_nonneg.mpr (band 3).2)])
  linarith only [b,k,large]

/-- A direction of small equatorial width forces a large pole contribution. -/
theorem band (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w)
    (n : unit z)
    (thin : ∀ i∈base, L≤shadow (family a h x y u p q v) A B z i ∧
      shadow (family a h x y u p q v) A B z i≤H)
    (cap : M≤1) (mass : ∀ i, l i≤M) :
    0.718*s < (1-M)*(H-L)+1.291*M := by
  let F := shadow (family a h x y u p q v) A B z
  obtain ⟨T,U,f,k⟩ := full_width m ab n (δ:=1.291) (by norm_num) (Or.inl le_rfl)
  change ∀ i,T≤F i ∧ F i≤U at f
  have b := wide (t:=t) (L:=(1-M)*L+M*T) (H:=(1-M)*H+M*U) m cd n large (by
    intro i
    obtain ⟨r,sub,wl,wh,_,id⟩ := read g z i
    obtain ⟨l0,u0⟩ := sub L H thin
    obtain ⟨r0,r1⟩ := sub T U (fun j _ => f j)
    rw [id]
    change _ ≤ (1-l i)*r+(l i-w i)*F 3+w i*F 4 ∧ (1-l i)*r+(l i-w i)*F 3+w i*F 4 ≤ _
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr cap),
          mul_le_mul_of_nonneg_left r0 (sub_nonneg.mpr (mass i)),
          mul_le_mul_of_nonneg_left (f 3).1 (sub_nonneg.mpr wh),
          mul_le_mul_of_nonneg_left (f 4).1 wl]
    linarith only [mul_le_mul_of_nonneg_left u0 (sub_nonneg.mpr cap),
        mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr (mass i)),
        mul_le_mul_of_nonneg_left (f 3).2 (sub_nonneg.mpr wh),
        mul_le_mul_of_nonneg_left (f 4).2 wl])
  have pm : 0≤M := le_trans (g 0).1 (le_trans (g 0).2.1 (mass 0))
  linarith only [b,mul_le_mul_of_nonneg_right k pm]

def narrow (P : Solid) (A B : Space) (δ : ℝ) :=
  ∃ z L H, unit z ∧ H-L≤δ ∧ ∀ i∈base,
    L≤shadow P A B z i ∧ shadow P A B z i≤H

theorem spread (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w)
    (f : narrow (family a h x y u p q v) A B 0.01) :
    ∃ i j, l i < 0.27705 ∧ 0.5566 < l j ∧ 0.27955 < l j-l i := by
  obtain ⟨i,lo⟩ := small m large ab cd g
  obtain ⟨z,L,H,n,h0,k⟩ := f
  have q : ∃ j, 0.5566 < l j := by
    by_contra! hi
    have ht := band m large ab cd g n k (by norm_num) hi
    linarith only [large,ht,h0]
  obtain ⟨j,hi⟩ := q
  exact ⟨i,j,lo,hi,by linarith⟩

end Five.Mass24Limit
