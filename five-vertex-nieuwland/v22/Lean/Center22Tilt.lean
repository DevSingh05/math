import Center22Center
/-! Test the three long equatorial edges together. Their losses in
projection are squares of differences of three real heights. -/
noncomputable section
namespace Five.Center22
open Tetra FourVertex Real Chord15 Tetra.Expansion Oblique14 Add18
open Passage17 (dev)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 36000
variable {a h x y u p q v s : ℝ} {c d : Space}
lemma narrow (m : Chamber a h x y u p q v) (k : dev x y u p q v ≤ 0.000113) :
    Axis20.Narrow (family a h x y u p q v) := by
  simp only [dev,Trial16.deviation,max_le_iff,abs_le] at k
  have yes {b r t : ℝ} (d : Trial16.deviation b r t ≤ 0.000113)
      {z : ℝ} (eq : z^2=t^2) (i : Vertex) (k : i∈base) :
      dist (family a h x y u p q v i) (!₂[b,r,z]:Space) ≤ 0.88 := by
    simp only [Trial16.deviation,max_le_iff,abs_le] at d
    have high : h≤0.8661 := by nlinarith only [m.hh,m.ah,sq_nonneg (a-0.5)]
    have b1 := abs_bound (a:=b) (b:=0.501) (by linarith only [d]) (by linarith only [d])
    have b2 := abs_bound (a:=1-b) (b:=0.501) (by linarith only [d]) (by linarith only [d])
    have b3 := abs_bound (a:=a-b) (b:=0.003) (by linarith only [m.al,d]) (by linarith only [m.ah,d])
    have h1 := abs_bound (a:=r) (b:=0.289) (by linarith only [d]) (by linarith only [d])
    have h2 := abs_bound (a:=h-r) (b:=0.578) (by linarith only [m.hl,d]) (by linarith only [high,d])
    have z1 := abs_bound (a:=t) (b:=0.646) (by linarith only [d]) (by linarith only [d])
    apply le_of_sq_le_sq _ (by norm_num)
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|rfl|rfl <;> norm_num [family,Real.dist_eq,sq_abs] <;>
      linarith only [b1,b2,b3,h1,h2,z1,eq]
  refine ⟨small m,yes (by simpa only [Trial16.deviation,max_le_iff,abs_le] using k.1) (neg_sq u),
    yes (t:=v) (by simpa only [Trial16.deviation,max_le_iff,abs_le] using k.2) rfl,?_⟩
  have b1 := abs_bound (a:=p-x) (b:=0.001) (by linarith only [k]) (by linarith only [k])
  have b2 := abs_bound (a:=q-y) (b:=0.001) (by linarith only [k]) (by linarith only [k])
  have b3 := abs_bound (a:=v+u) (b:=1.291) (by linarith only [k]) (by linarith only [k])
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  norm_num [family,Real.dist_eq,sq_abs]
  linarith only [b1,b2,b3]
lemma gaps {X Y Z : ℝ} (a : 0.112^2<(X-Y)^2 ∧ (X-Y)^2≤0.05)
    (b : 0.112^2<(X-Z)^2 ∧ (X-Z)^2≤0.05)
    (e : 0.112^2<(Y-Z)^2 ∧ (Y-Z)^2≤0.05) : False := by
  have k {t : ℝ} (r : 0.112^2<t^2 ∧ t^2≤0.05) : (-0.224<t ∧ t<0.224) ∧ (t< -0.112 ∨ 0.112<t) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · nlinarith only [r.2,sq_nonneg (t+0.224)]
    · nlinarith only [r.2,sq_nonneg (t-0.224)]
    by_contra! h
    nlinarith only [r.1,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  obtain ⟨a1,a2|a2⟩ := k a <;> obtain ⟨b1,b2|b2⟩ := k b <;>
    obtain ⟨c1,c2|c2⟩ := k e <;> linarith only [a1,a2,b1,b2,c1,c2]

theorem angle (al : 0.4994≤a) (hl : 0.8656854≤h) (m : Chamber a h x y u p q v) (k : dev x y u p q v ≤ 0.000113)
    (ps : 1.007≤s) (f : fits (family a h x y u p q v) s c d) :
    0.05 < Add18.sq c d vertical := by
  by_contra! no
  let P := family a h x y u p q v
  have t := narrow m k
  obtain ⟨n,H,_⟩ := pythag f.1
  have sp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.007) ps 2
  have edge (i j : Vertex) (r z : ℝ) (w : P i-P j= !₂[r,z,0])
      (l : 0.9988≤r^2+z^2) (e : r^2+z^2≤1) :
      0.967^2<s^2*Add18.sq c d (P i-P j) ∧ (s^2*Add18.sq c d (P i-P j)≤1 →
        0.112^2<(⟪n,P i⟫-⟪n,P j⟫)^2 ∧ (⟪n,P i⟫-⟪n,P j⟫)^2≤0.05) := by
    have j1 : 0.95*(r^2+z^2) ≤ Add18.sq c d (P i-P j) := by
      rw [w]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [no]) (by positivity))
        (compression f.1 _ _)
    have j2 := mul_le_mul_of_nonneg_right sp (show 0≤Add18.sq c d (P i-P j) by linarith only [j1,l])
    have j3 := H (P i-P j)
    have eq : ‖P i-P j‖^2=r^2+z^2 := by
      rw [w,←real_inner_self_eq_norm_sq,Shadow9.dot];norm_num;ring
    rw [eq,inner_sub_right] at j3
    constructor
    · linarith only [l,j1,j2]
    intro h
    constructor <;> linarith only [l,j1,j2,j3,e,h]
  have x1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.4994) al 2
  have x2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.8656854) hl 2
  have A := edge 0 1 (-1) 0 (by ext i;fin_cases i <;> norm_num [P,family]) (by norm_num) (by norm_num)
  have B := edge 0 2 (-a) (-h) (by ext i;fin_cases i <;> norm_num [P,family])
    (by linarith only [x1,x2]) (by linarith only [m.hh,m.ah])
  have C := edge 1 2 (1-a) (-h) (by ext i;fin_cases i <;> norm_num [P,family])
    (by linarith only [x1,x2,m.ah]) (by linarith only [m.hh])
  have flip (i j : Vertex) (b : 0.967^2<s^2*Add18.sq c d (P i-P j)) :
      0.967^2<s^2*Add18.sq c d (P j-P i) := by
    rw [←neg_sub];simpa only [Add18.sq,inner_neg_right,neg_sq] using b
  exact gaps (A.2 (Axis20.blocked t f 0 1 2 B.1 C.1)) (B.2 (Axis20.blocked t f 0 2 1 A.1 (flip 1 2 C.1)))
    (C.2 (Axis20.blocked t f 1 2 0 (flip 0 1 A.1) (flip 0 2 B.1)))
theorem separated (al : 0.4994≤a) (ah : a≤0.5) (hl : 0.8656854≤h) (b : (1-a)^2+h^2≤1)
    (k : dev x y u p q v ≤ 0.000113) (ps : 1.007≤s)
    (f : fits (family a h x y u p q v) s c d) :
    0.288^2 < sq c d (family a h x y u p q v 4 - family a h x y u p q v 3) := by
  have devs := k
  simp only [dev,Trial16.deviation,max_le_iff,abs_le] at k
  have m : Chamber a h x y u p q v := by
    refine ⟨by linarith only [al],ah,by linarith only [hl],b,?_,?_⟩ <;> constructor <;> linarith only [k]
  have hd := abs_bound (a:=p-x) (b:=0.000226) (by linarith only [k]) (by linarith only [k])
  have he := abs_bound (a:=q-y) (b:=0.000226) (by linarith only [k]) (by linarith only [k])
  have hT := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.29) (show 1.29≤u+v by linarith only [k]) 2
  let X : Space := !₂[p-x,q-y,0]
  let Y : Space := family a h x y u p q v 4 - family a h x y u p q v 3
  have eq : Y-X=(u+v) • vertical := by
    ext i;fin_cases i <;> simp [Y,X,family,vertical,add_comm]
  have w := angle al hl m devs ps f
  have z := mul_lt_mul_of_pos_right w (sq_pos_of_pos (add_pos m.low.ul m.up.ul))
  obtain ⟨n,t,_⟩ := pythag f.1
  have r := t X
  rw [←real_inner_self_eq_norm_sq,Shadow9.dot X X] at r
  have z1 : sq c d X ≤ (p-x)^2+(q-y)^2 := by
    change sq c d X+_=(p-x)*(p-x)+(q-y)*(q-y)+0*0 at r
    linarith only [r,sq_nonneg ⟪n,X⟫]
  have b : sq c d (Y-X) ≤ 1.002*sq c d Y+501*sq c d X := by
    simp only [Add18.sq,inner_sub_right]
    linarith only [sq_nonneg (⟪c,Y⟫+500*⟪c,X⟫),sq_nonneg (⟪d,Y⟫+500*⟪d,X⟫)]
  have step : sq c d (Y-X)=sq c d vertical*(u+v)^2 := by
    rw [eq];simp only [Add18.sq,real_inner_smul_right];ring
  change _ < sq c d Y
  linarith only [z,b,z1,step,hd,he,hT]

#print axioms angle
#print axioms separated
end Five.Center22
