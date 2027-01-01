import Chord15Width
import Chord15Blend
/-! The two projected segments give a quantitative passage for any
triangle shape and arbitrary displacement of both poles. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4300000
set_option maxRecDepth 34000
variable {P : Solid} {n c u : Space} {i j : Vertex} {L Z D K A s : ℝ}

def Size (P : Solid) (A : ℝ) :=
  ∀ i ∈ base, ∀ j ∈ base, dist (P j) (P i) ≤ A

theorem place (f : Frame P n c u i j L Z) (m : Meets P) (ax : P 4-P 3=D • n)
    (pd : 0<D) (ps : 0<s) (w : ∀ a ∈ base, ∀ b ∈ base, ⟪u,P a⟫-⟪u,P b⟫ ≤ K*L)
    (small : s*(K*D+dist (P j) (P i)) ≤ D) : Witness P s := by
  have e : shot c n (P 4)-shot c n (P 3)=(0,D) := by
    ext <;> simp only [shot,Prod.fst_sub,Prod.snd_sub,←inner_sub_right,ax,real_inner_smul_right,
      f.cn.2.2,f.cn.2.1,mul_one,mul_zero]
  apply budget f.cn f.uc i j 3 4 (r:=s*K) f.len pd ps f.edge e
  · intro a b
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lift_span m ax f.un w a b) ps.le
  intro a b
  apply (mul_le_mul_of_nonneg_left (cost f m ax a b) ps.le).trans
  linarith only [mul_le_mul_of_nonneg_right small f.len.le]

theorem estimate (f : Meter.Full P) (m : Meets P) (d : 0<dist (P 4) (P 3))
    (e : Size P A) :
    dist (P 4) (P 3)/(R*dist (P 4) (P 3)+A) ≤ number (hull P) := by
  obtain ⟨n,g,ax⟩ := axis d
  obtain ⟨c,u,i,j,L,Z,b⟩ := chart f m g ax
  have z := e i b.first j b.last
  have a : 0≤A := dist_nonneg.trans z
  have den := add_pos_of_pos_of_nonneg (mul_pos rpos d) a
  have p := div_pos d den
  apply Five.lower f p (place b m ax d p (narrow b) ?_)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right z _) p.le)
  exact (div_mul_cancel₀ _ den.ne').le

theorem ratio (f : Meter.Full P) (m : Meets P) (d : 0<dist (P 4) (P 3))
    (e : Size P A) (sm : s*(R*dist (P 4) (P 3)+A) ≤ dist (P 4) (P 3)) :
    s ≤ number (hull P) := by
  have pa := dist_nonneg.trans (e 0 (by decide) 1 (by decide))
  exact ((le_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos rpos d) pa)).mpr sm).trans (estimate f m d e)

theorem long (f : Meter.Full P) (m : Meets P) (d : 0<dist (P 4) (P 3))
    (e : Size P A) (l : 7.89*A ≤ dist (P 4) (P 3)) :
    1.00728 ≤ number (hull P) := by
  apply ratio f m d e
  linarith only [mul_le_mul_of_nonneg_right rtop d.le,l,d]

theorem ten (f : Meter.Full P) (m : Meets P) (d : 0<dist (P 4) (P 3))
    (e : Size P A) (l : 10*A ≤ dist (P 4) (P 3)) :
    1.035 ≤ number (hull P) := by
  apply ratio f m d e
  linarith only [mul_le_mul_of_nonneg_right rtop d.le,l,d]

#print axioms estimate
#print axioms long
#print axioms ten
end Five.Chord15
