import Passage12
/-! Width of the image on any plane. Rotate its longest projected
difference to the marked diameter of the rational five-direction fan. -/
noncomputable section
namespace Five.Broad13
open Tetra FourVertex Tetra.Expansion Real Rod
open scoped RealInnerProductSpace
set_option maxHeartbeats 3600000
set_option maxRecDepth 25000

theorem planar (A B : Data)
    (disk : ∀ i j, (A i-A j)^2+(B i-B j)^2 ≤ 1) :
    ∃ p q : ℝ, p^2+q^2=1 ∧ ∀ i j,
      p*A i+q*B i-(p*A j+q*B j) ≤ 0.9510566 := by
  let d (v : Vertex × Vertex) := (A v.1-A v.2)^2+(B v.1-B v.2)^2
  obtain ⟨⟨i,j⟩,_,big⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  let a := A i-A j
  let b := B i-B j
  have major (k l) : (A k-A l)^2+(B k-B l)^2 ≤ a^2+b^2 :=
    big (k,l) (Finset.mem_univ _)
  rcases le_or_gt (a^2+b^2) 0 with tiny|pos
  · refine ⟨1,0,by norm_num,fun k l => ?_⟩
    nlinarith only [major k l,tiny,sq_nonneg (B k-B l),sq_nonneg (A k-A l-1/2)]
  have bound : a^2+b^2 ≤ 1 := disk i j
  have ij : i ≠ j := by
    rintro rfl
    simp [a,b] at pos
  let σ := Equiv.swap 1 i
  let τ := Equiv.swap 0 (σ.symm j)
  let f := τ.trans σ
  have dif : (1:Vertex) ≠ σ.symm j := by
    intro h
    have t := congrArg σ h
    rw [σ.apply_symm_apply,show σ 1=i from Equiv.swap_apply_left _ _] at t
    exact ij t
  have f0 : f 0=j := by simp [f,τ]
  have f1 : f 1=i := by
    change σ (Equiv.swap 0 (σ.symm j) 1) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1:Vertex) ≠ 0) dif]
    exact Equiv.swap_apply_left _ _
  let U : Data := fun k => (a*(A (f k)-A j)+b*(B (f k)-B j))/(a^2+b^2)
  let V : Data := fun k => (a*(B (f k)-B j)-b*(A (f k)-A j))/(a^2+b^2)
  have hu0 : U 0=0 := by simp [U,f0]
  have hv0 : V 0=0 := by simp [V,f0]
  have hu1 : U 1=1 := by
    dsimp only [U];rw [f1,div_eq_iff pos.ne'];unfold a b;ring
  have hv1 : V 1=0 := by
    dsimp only [V];rw [f1,div_eq_zero_iff];left;unfold a b;ring
  have diam (r s) : (U r-U s)^2+(V r-V s)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    have e : ((U r-U s)^2+(V r-V s)^2)*(a^2+b^2) =
        (A (f r)-A (f s))^2+(B (f r)-B (f s))^2 := by
      unfold U V
      field_simp
      ring
    rw [e,one_mul]
    exact major _ _
  obtain ⟨k,_,fit⟩ := Shape12.narrow U V hu0 hu1 hv0 hv1 diam
  let x := Shape12.ax k
  let y := Shape12.ay k
  let D := √(a^2+b^2)
  have ld : 0 < D := Real.sqrt_pos.mpr pos
  have ed : D^2=a^2+b^2 := Real.sq_sqrt pos.le
  have ud : D ≤ 1 := by nlinarith only [bound,ed]
  have eu : x^2+y^2=1 := Shape12.unit k
  refine ⟨(x*a-y*b)/D,(x*b+y*a)/D,?_,?_⟩
  · rw [div_pow,div_pow,←add_div,div_eq_iff (by positivity),ed]
    linarith only [congrArg (fun t => t*(a^2+b^2)) eu]
  intro r s
  have hh := mul_le_mul_of_nonneg_left (fit (f.symm r) (f.symm s)).le ld.le
  apply le_trans _ (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 0.9510566) ud)
  refine le_trans (le_of_eq ?_) hh
  simp only [Shape12.val,U,V,Equiv.apply_symm_apply,←ed]
  change _ = D*(x*(_/_)+y*(_/_)-(x*(_/_)+y*(_/_)))
  field_simp
  ring
#print axioms planar
end Five.Broad13
