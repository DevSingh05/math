import Mass24Energy
import Mass24Lift

/-! Necessary weight ranges for the physical five-point placement.
The first estimate holds in arbitrary frames. A thin host equator
forces a much larger gap between two of the masses. -/
noncomputable section
namespace Five.Mass24Limit
open Tetra Real FourVertex Tetra.Expansion Oblique14
open Center23 (unit shadow normal linear reduced)
open Center24 (Near central mean)
open Chord15 (base)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 7600000
set_option maxRecDepth 34000
variable {a h x y u p q v s L H δ M : ℝ} {P : Solid}
variable {A B C D : Space} {z t : Plane} {l w : Vertex → ℝ}

lemma pole_bound (m : Near a h x y u p q v) (ab : Ortho2 A B) (nz : unit z)
    (bound : ∀ i∈base,shadow (family a h x y u p q v) A B z i ≤ H) :
    let R := shadow (family a h x y u p q v) A B z
    R 3≤H+0.646 ∧ R 4≤H+0.646 := by
  intro R
  let n := z.1 • A+z.2 • B
  have eq : ⟪n,n⟫=1 := normal ab nz
  have k := Center24.projections m eq 0
  simp only [Center24.dir,add_zero] at k
  have data := m.poles
  simp only [Passage17.dev,Trial16.deviation,max_le_iff,abs_le] at data
  rw [Shadow9.dot] at eq
  have h2 := (Center23.unit_bound eq).2.2
  have uu := Center23.small_product (show |u| ≤ 0.6454 by rw [abs_le];constructor <;>linarith only [data]) h2
  have vv := Center23.small_product (show |v| ≤ 0.6454 by rw [abs_le];constructor <;>linarith only [data]) h2
  unfold R
  simp only [linear] at bound ⊢
  unfold n at k uu vv
  constructor <;> linarith only [bound 0 (by decide),bound 1 (by decide),bound 2 (by decide),
    abs_le.mp k.1,abs_le.mp k.2,abs_le.mp uu,abs_le.mp vv]

theorem necessary (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w) :
    ∃ i, 0.1436*(s-1.00693) < 0.646*l i := by
  let P := family a h x y u p q v
  let H := shot A B ∘ P
  let V := shot C D ∘ P
  let t0 := t+(s-1.00693) • mean V
  have no : ∃ i,(1.00693:ℝ) • V i+t0 ∉ Center24.opening P A B base := by
    by_contra! yes
    have fit : Center24.using_set P base 1.00693 := ⟨A,B,C,D,ab,cd,t0,yes⟩
    have bad := triangle_bound m (Center24.enlarge fit (i:=0) (j:=1) (k:=2) (by decide))
    exact lt_irrefl _ bad
  obtain ⟨i,out⟩ := no
  have ne : base.Nonempty := by decide
  obtain ⟨z,n,sep⟩ := Center24.separate H ne out
  obtain ⟨j,top,mid⟩ := Center24.clearance (Center23.central_wide (central m)) cd n
  obtain ⟨k,hk,cap⟩ := Finset.exists_max_image base (shadow P A B z) ne
  obtain ⟨k0,_,bottom⟩ := Finset.exists_min_image base (shadow P A B z) ne
  let a0 := shadow P A B z k
  have h0 : ∀ i∈base,shadow P A B z i≤a0 := cap
  obtain ⟨q0,q1⟩ := pole_bound m ab n h0
  obtain ⟨r,sub,wl,wh,lh,f⟩ := read g z j
  have r0 := (sub (shadow P A B z k0) a0 (fun i hi => ⟨bottom i hi,cap i hi⟩)).2
  have upper : s*pay z (V j)+pay z t ≤ a0 + 0.646*l j := by
    change s*pay z (V j)+pay z t = _ at f
    linarith only [f,mul_le_mul_of_nonneg_left r0 (sub_nonneg.mpr lh),
      mul_le_mul_of_nonneg_left q0 (sub_nonneg.mpr wh),mul_le_mul_of_nonneg_left q1 wl]
  have shift : a0<1.00693*pay z (V i)+pay z t+(s-1.00693)*pay z (mean V) := by
    have v := sep k hk
    change a0 < pay z ((1.00693:ℝ) • V i+t0) at v
    rw [show pay z ((1.00693:ℝ) • V i+t0)=
      1.00693*pay z (V i)+pay z t+(s-1.00693)*pay z (mean V) by simp [t0,pay];ring] at v
    exact v
  refine ⟨j,?_⟩
  have top_i : pay z (V i) ≤ pay z (V j) := top i
  change pay z (mean V)+0.1436 < pay z (V j) at mid
  linarith only [upper,shift,top_i,mul_le_mul_of_nonneg_left mid.le
    (show 0≤s-1.00693 by linarith only [large])]

theorem limits (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w) :
    (∃ i, l i<0.27705) ∧ (∃ j, 0.0000155<l j) := by
  obtain ⟨j,k⟩ := necessary m large ab cd g
  exact ⟨small m large ab cd g,j,by linarith only [large,k]⟩

theorem reference (m : Near a h x y u p q v)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D Origin.scale t l w) :
    (∃ i, l i<0.27705) ∧ (∃ j, 0.000065<l j) := by
  have h0 : 1.007≤Origin.scale := by linarith only [Origin.scale_interval.1]
  obtain ⟨j,k⟩ := necessary m h0 ab cd g
  exact ⟨small m h0 ab cd g,j,by linarith only [Origin.scale_interval.1,k]⟩

/-- When the projected equator lies on a line, the mass range widens
even further. The line may also be a single point. -/
theorem segment (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (g : Fit (family a h x y u p q v) A B C D s t l w)
    (line : ∃ Y Z : Plane, ∀ i∈base, ∃ r : ℝ,
      shot A B (family a h x y u p q v i) = Y + r • Z) :
    ∃ i j, l i < 0.27705 ∧ 0.56005 < l j ∧ 0.283 < l j-l i := by
  obtain ⟨Y,Z,hz⟩ := line
  obtain ⟨z,n,q0⟩ := Center23.perp Z.1 Z.2
  have flat (i) (hi : i∈base) :
      shadow (family a h x y u p q v) A B z i=pay z Y := by
    obtain ⟨r,eq⟩ := hz i hi
    rw [Center23.shadow,eq]
    simp only [pay,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (fun x => r*x) q0]
  obtain ⟨i,k⟩ := small m large ab cd g
  have high : ∃ j, 0.56005 < l j := by
    by_contra! hi
    have z0 := band m large ab cd g n
      (fun i r => ⟨(flat i r).ge,(flat i r).le⟩) (by norm_num) hi
    linarith only [large,z0]
  obtain ⟨j,l0⟩ := high
  exact ⟨i,j,k,l0,by linarith⟩

/-- Any unweighted fit lifts to weights. Every such representation
obeys the two-sided estimates, including the thin-equator case. -/
theorem physical (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (f : Triple22.fit (panel (family a h x y u p q v) A B)
      (shot C D ∘ family a h x y u p q v) s) :
    ∃ t l w, Fit (family a h x y u p q v) A B C D s t l w ∧
      (∃ i, l i<0.27705) ∧ (∃ j,0.0000155<l j) ∧
      (narrow (family a h x y u p q v) A B 0.01 → ∃ i j,0.27955<l j-l i) := by
  obtain ⟨t,l,w,g⟩ := equivalent.mp f
  obtain ⟨p0,p1⟩ := limits m large ab cd g
  refine ⟨t,l,w,g,p0,p1,fun n => ?_⟩
  obtain ⟨i,j,_,_,k⟩ := spread m large ab cd g n
  exact ⟨i,j,k⟩

#print axioms segment
#print axioms physical
#print axioms small
#print axioms spread
#print axioms necessary
#print axioms limits
#print axioms reference
end Five.Mass24Limit
