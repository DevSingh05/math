import SharpNumber
import RightFrame
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 2700000

/-- The host face is viewed along its normal. -/
theorem inFace {a j h X Y U V : ℝ}
    (pa : 0 < a) (ph : 0 < h) (lo : 0 ≤ V)
    (l : j * (V/h) ≤ U) (r : U + (a-j)*(V/h) ≤ a) :
    Inside ![a,j,X,0] ![0,h,Y,0] U V := by
  let u := (U-j*(V/h))/a
  let v := V/h
  have p : 0 ≤ u := div_nonneg (sub_nonneg.mpr l) pa.le
  have q : 0 ≤ v := div_nonneg lo ph.le
  have z : 0 ≤ 1-u-v := by
    have eq : u*a = U-j*v := div_mul_cancel₀ _ pa.ne'
    apply nonneg_of_mul_nonneg_right _ pa
    unfold v at *
    linarith only [eq,r]
  refine ⟨![u,v,0,1-u-v], ⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [p,q,z]
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four,u,v,pa.ne']; ring
  · simp [Fin.sum_univ_four,v,ph.ne']

theorem third_point {a j h s y z : ℝ}
    (ha : 0.539 ≤ a ∧ a ≤ 0.55) (hj : 0.26 ≤ j ∧ j ≤ 0.3)
    (hh : 0.94 ≤ h) (hs : 1 ≤ s ∧ s ≤ 1.08)
    (hy : 0.20 ≤ y ∧ y ≤ 0.31) (hz : 0 ≤ z ∧ z ≤ 0.56) (U V : ℝ) :
    Inside ![a,j,U,0] ![0,h,V,0] (s*y) (s*z) := by
  have pa : 0 < a := by linarith
  have ph : 0 < h := by linarith
  have p : 0 ≤ s*z := mul_nonneg (by linarith) hz.1
  have L : 0 ≤ s*z/h := div_nonneg p ph.le
  have u : s*z/h ≤ 0.65 := by
    apply (div_le_iff₀ ph).mpr
    nlinarith only [hh,mul_le_mul hs.2 hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 1.08)]
  have sj := mul_le_mul hj.2 u L (by norm_num : (0:ℝ) ≤ 0.3)
  have sj' := mul_le_mul (by linarith : a-j ≤ 0.29) u L (by norm_num : (0:ℝ) ≤ 0.29)
  apply inFace pa ph p
  · linarith only [sj,mul_le_mul hs.1 hy.1 (by norm_num : (0:ℝ) ≤ 0.20) (by linarith : 0 ≤ s)]
  · linarith only [sj',ha.1,mul_le_mul hs.2 hy.2 (by linarith : 0 ≤ y) (by norm_num : (0:ℝ) ≤ 1.08)]

theorem stretch_left {m a x d : ℝ}
    (aa : a^2 = m) (dd : x^2+d^2 = m) (pa : 0<a) (pd : 0<d)
    (mm : M ≤ m) (hx : m/2 ≤ x) :
    scale M ≤ a/d := by
  have pm : 0 < m := by linarith [M_root.lo]
  have pe : 0 < 4-M := by linarith [M_root.hi]
  unfold scale
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,aa,div_le_div_iff₀ pe (sq_pos_of_pos pd)]
  have x2 : (m/2)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) hx _
  have b : d^2 ≤ m-m^2/4 := by linarith only [dd,x2]
  have cap := mul_le_mul_of_nonneg_left mm pm.le
  nlinarith only [b,cap]

theorem place_left {e : Edges} (g : Good e)
    (t r v m k n : ℝ)
    (ht : e 0 3 = t) (hr : e 0 1 = r) (hv : e 0 2 = v)
    (hm : e 1 3 = m) (hk : e 2 3 = k) (hn : e 1 2 = n)
    (tr : r ≤ t) (pr : 0.99 ≤ r) (pt : t ≤ 1) (pv : 0.99 ≤ v ∧ v ≤ 1)
    (mm : M ≤ m) (cap : m ≤ 0.300725)
    (kb : m ≤ k ∧ k ≤ m+0.01) (nb : m ≤ n ∧ n ≤ m+0.01) :
    ∃ s, Fits e s ∧ scale M ≤ s := by
  have ml : 0.290724 ≤ m := (coarse M_root).1.trans mm
  let T := √t
  let a := √m
  have T2 : T^2=t := Real.sq_sqrt (by linarith only [tr,pr])
  have a2 : a^2=m := Real.sq_sqrt (by linarith only [ml])
  have tb : 0.994 ≤ T ∧ T ≤ 1 := by
    constructor <;> nlinarith only [pr,tr,pt,T2,show 0 ≤ T from Real.sqrt_nonneg _]
  have ab : 0.539 ≤ a ∧ a ≤ 0.55 := by
    constructor <;> nlinarith only [a2,ml,cap,show 0 ≤ a from Real.sqrt_nonneg _]
  have t0 : 0<T := by linarith only [tb.1]
  have a0 : 0<a := by linarith only [ab.1]
  let x := (t+m-r)/(2*T)
  let j := (t+m-r)/(2*a)
  have ex : 2*T*x = t+m-r := mul_div_cancel₀ _ (by positivity)
  have ej : 2*a*j = t+m-r := mul_div_cancel₀ _ (by positivity)
  have xb : 0.14 ≤ x ∧ x ≤ 0.16 := by
    unfold x
    rw [le_div_iff₀ (by positivity : 0 < 2*T),div_le_iff₀ (by positivity : 0 < 2*T)]
    constructor <;> linarith only [tb.1,tb.2,ml,cap,pr,pt,tr]
  have jb : 0.26 ≤ j ∧ j ≤ 0.3 := by
    unfold j
    rw [le_div_iff₀ (by positivity : 0 < 2*a),div_le_iff₀ (by positivity : 0 < 2*a)]
    constructor <;> linarith only [ab.1,ab.2,ml,cap,pr,pt,tr]
  let d := √(m-x^2)
  let h := √(t-j^2)
  have dd : x^2+d^2=m := by
    unfold d; rw [Real.sq_sqrt (by nlinarith only [ml,xb.1,xb.2] : 0 ≤ m-x^2)]; ring
  have hh : j^2+h^2=t := by
    unfold h; rw [Real.sq_sqrt (by nlinarith only [pr,tr,jb.1,jb.2] : 0 ≤ t-j^2)]; ring
  have db : 0.51 ≤ d ∧ d ≤ 0.55 := by
    have dp : 0 ≤ d := Real.sqrt_nonneg _
    constructor <;> nlinarith only [dp,dd,ml,cap,xb.1,xb.2,sq_nonneg x]
  have hb : 0.94 ≤ h := by nlinarith only [hh,pr,tr,jb.1,jb.2,show 0 ≤ h from Real.sqrt_nonneg _]
  have d0 : 0 < d := by linarith only [db.1]
  have h0 : 0 < h := by linarith only [hb]
  let s := a/d
  have sd : s*d=a := div_mul_cancel₀ _ d0.ne'
  have xlo : m/2 ≤ x := by
    apply le_of_mul_le_mul_left _ t0
    linarith only [ex,tr,mul_le_mul_of_nonneg_right tb.2 (by linarith only [ml] : 0 ≤ m)]
  have big : scale M ≤ s := stretch_left a2 dd a0 d0 mm xlo
  have sb : 1 ≤ s ∧ s ≤ 1.08 := by
    refine ⟨by linarith only [big,scale_interval M_root],?_⟩
    apply (div_le_iff₀ d0).mpr
    linarith only [db.1,ab.2]
  let X := (t+k-v)/(2*T)
  let Y := ((m+k-n)/2-x*X)/d
  have eX : 2*T*X = t+k-v := mul_div_cancel₀ _ (by positivity)
  have eY : 2*(x*X+d*Y) = m+k-n := by
    unfold Y; rw [mul_div_cancel₀ _ d0.ne']; ring
  have xB : 0.135 ≤ X ∧ X ≤ 0.166 := by
    unfold X
    rw [le_div_iff₀ (by positivity : 0 < 2*T),div_le_iff₀ (by positivity : 0 < 2*T)]
    constructor <;> linarith only [tb.1,tb.2,pr,tr,pt,kb.1,kb.2,ml,cap,pv.1,pv.2]
  have yB : 0.20 ≤ Y ∧ Y ≤ 0.31 := by
    unfold Y
    rw [le_div_iff₀ d0,div_le_iff₀ d0]
    constructor <;> nlinarith only [ml,cap,kb.1,kb.2,nb.1,nb.2,db.1,db.2,xb.1,xb.2,xB.1,xB.2]
  let Z := √(k-X^2-Y^2)
  have zz : X^2+Y^2+Z^2=k := by
    unfold Z; rw [Real.sq_sqrt (by nlinarith only [ml,kb.1,xB.1,xB.2,yB.1,yB.2] : 0 ≤ k-X^2-Y^2)]; ring
  have zb : 0 ≤ Z ∧ Z ≤ 0.56 :=
    ⟨Real.sqrt_nonneg _,by nlinarith only [zz,kb.2,cap,sq_nonneg X,sq_nonneg Y]⟩
  have plug := SharpRight.frame (e:=e) (S:=T) (x:=x) (y:=d) (X:=X) (Y:=Y) (Z:=Z)
    g.data (T2.trans ht.symm) (dd.trans hm.symm) (zz.trans hk.symm)
    (by rw [ht,hm,hr,ex]) (by rw [ht,hk,hv,eX]) (by rw [hm,hk,hn,eY])
  have rotated : View (ordered e (Equiv.refl I)) ![0,d,Y,0] ![0,0,Z,0] ![T,x,X,0] := by
    intro i j
    change _ = e i j
    linarith only [plug i j]
  let σ : Equiv.Perm I := Equiv.swap 0 1
  have p0 : ordered e σ 0 3 = m := hm
  have p1 : ordered e σ 1 3 = t := ht
  have p01 : ordered e σ 0 1 = r := (g.data.2 _ _).trans hr
  obtain ⟨U,V,W,host⟩ := SharpRight.complete (g.perm σ) a0 h0
    (a2.trans p0.symm) (hh.trans p1.symm) (by rw [p0,p1,p01]; linarith only [ej])
  refine ⟨s,reorder_two host rotated ?_,big⟩
  intro i
  fin_cases i
  · change Inside _ _ (s*0) (s*0)
    rw [mul_zero]
    apply inFace a0 h0 <;> simp [a0.le]
  · change Inside _ _ (s*d) (s*0)
    rw [sd,mul_zero]
    apply inFace a0 h0 <;> simp [a0.le]
  · exact third_point ab jb hb sb yB zb U V
  · change Inside _ _ (s*0) (s*0)
    rw [mul_zero]
    apply inFace a0 h0 <;> simp [a0.le]

#print axioms place_left
end Tetra.Spike
