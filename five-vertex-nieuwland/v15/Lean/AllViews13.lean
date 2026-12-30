import Pair13
/-! Only two disks remain continuous. The solution of each finite
system includes its scale, planar rotation and two translations. -/
noncomputable section
namespace Five.Disk13
open Tetra Tetra.Expansion FourVertex Panel13 Vertex13
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

lemma recover {P : Solid} {h d : Disk} {b : Bool} {z : Vec}
    (g : fits (H P h) (Q P d b) z) (pos : 0 < sqr z) :
    Witness P (Real.sqrt (sqr z)) := by
  let r := Real.sqrt (sqr z)
  have pr : 0 < r := Real.sqrt_pos.mpr pos
  have n : (z 0/r)^2 + (z 1/r)^2 = 1 := by
    rw [div_pow,div_pow,←add_div]
    change sqr z / (Real.sqrt (sqr z))^2 = 1
    rw [Real.sq_sqrt pos.le,div_self pos.ne']
  let m := turn (right d b) n (show (1:ℝ)^2=1 by norm_num)
  refine ⟨_,_,_,_,(z 2,z 3),plane h,m,?_⟩
  intro i
  have e : r • shot ((z 0/r) • U d+(z 1/r) • (sign b • V d))
      ((1:ℝ) • ((z 0/r) • (sign b • V d)-(z 1/r) • U d)) (P i) + (z 2,z 3) =
      send z (Q P d b i) := by
    ext <;> simp [Q,Panel13.image,send,shot,inner_add_left,inner_sub_left,
      real_inner_smul_left] <;> field_simp
  change r • _ + (z 2,z 3) ∈ _
  rw [e]
  exact g i

def beats (P : Solid) (s : ℝ) : Prop :=
  ∃ (h d : Disk) (b : Bool) (j : Ticket),
    valid (H P h) (Q P d b) j ∧ s^2 < sqr (answer (H P h) (Q P d b) j)

theorem criterion {P : Solid} (f : Meter.Full P) {s : ℝ} (ps : 0 < s) :
    s < number (hull P) ↔ beats P s := by
  constructor
  · intro gt
    obtain ⟨r,a,k⟩ := exists_between gt
    obtain ⟨u,v,c,l,x,y,_,_,_,_,o,m,g⟩ :=
      Box7.rational_fit (Uniform.passes_below f (ps.trans a) k)
    have fit : Witness P r := ⟨u,v,c,l,((x:ℝ),(y:ℝ)),o,m,fun i => Box7.inside_of_signs (g i)⟩
    obtain ⟨h,d,b,z,n,e⟩ := remove P fit
    obtain ⟨j,t,top⟩ := Panel13.maximum (wide_image f (plane h)) (wide_image f (right d b))
    refine ⟨h,d,b,j,t,?_⟩
    have hi := top z n
    rw [e] at hi
    exact (by nlinarith only [ps,a] : s^2<r^2).trans_le hi
  rintro ⟨h,d,b,j,u,t⟩
  have p := (sq_nonneg _).trans_lt t
  have a : fits (H P h) (Q P d b) (answer (H P h) (Q P d b) j) :=
    (agrees (wide_image f (plane h)) _).mp u.2
  exact lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt t)
    (Five.lower f (Real.sqrt_pos.mpr p) (recover a p))

theorem threshold {P : Solid} (f : Meter.Full P) {s : ℝ} (ps : 1 < s) :
    s ≤ number (hull P) ↔ ∀ r : ℝ, 1 < r → r < s → beats P r := by
  refine ⟨fun h r p lt => (criterion f (zero_lt_one.trans p)).mp (lt.trans_le h),?_⟩
  intro m
  by_contra! low
  obtain ⟨r,q,k⟩ := exists_between (max_lt ps low)
  exact (not_lt_of_ge (le_max_right _ _ |>.trans q.le))
    ((criterion f (zero_lt_one.trans ((max_lt_iff.mp q).1))).mpr
      (m r (max_lt_iff.mp q).1 k))
#print axioms criterion
#print axioms threshold
end Five.Disk13
