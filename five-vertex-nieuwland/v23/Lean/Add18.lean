import Add18Disk
/-! The cone exclusion leaves a smaller search disk. On a full
eight-dimensional box the moving poles have to be separated by more
than 0.05, even though a different construction attains the target. -/
noncomputable section
namespace Five.Add18
open Tetra FourVertex Real Chord15 Tetra.Expansion Oblique14
open Disk13 (Disk Q H)
open Panel13 Vertex13
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

variable {a h x y u p q v s : ℝ} {c d : Space}

theorem annulus (m : Chamber a h x y u p q v) :
    Passage13.sufficient (family a h x y u p q v) ↔
    ∃ (w b : Disk) (g : Bool) (j : Ticket), 0.008<b.val.1^2+b.val.2^2 ∧
     valid (H (family a h x y u p q v) w) (Q (family a h x y u p q v) b g) j ∧
     Origin.scale^2 ≤ sqr (answer (H (family a h x y u p q v) w)
       (Q (family a h x y u p q v) b g) j) := by
  constructor
  · rintro ⟨w,b,g,j,val,e⟩
    have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v)
      (by linarith only [m.hl]) m.low.ul
    refine ⟨w,b,g,j,?_,val,e⟩
    apply disk m ((agrees (wide_image dim (Disk13.plane w)) _).mp val.2)
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.007)
      (show 1.007≤Origin.scale by linarith only [Origin.scale_interval.1]) 2).trans e
  rintro ⟨w,b,g,j,_,v,e⟩
  exact ⟨w,b,g,j,v,e⟩

def Near (x y u : ℝ) :=
  0.475≤x ∧ x≤0.525 ∧ 0.2867≤y ∧ y≤0.30 ∧ 0.58≤u ∧ u≤0.6455

def Region (a h x y u p q v : ℝ) :=
  0.498≤a ∧ a≤0.4986 ∧ 0.864≤h ∧ h≤0.8648 ∧ Near x y u ∧ Near p q v

lemma foot (n : Near x y u) : Foot x y u := by
  unfold Near at n;constructor <;> linarith only [n]

lemma focus (n : Near x y u) : Core16.Focus x y u := by
  unfold Near at n;unfold Core16.Focus;split_ands <;> linarith only [n]

lemma chamber (z : Region a h x y u p q v) : Chamber a h x y u p q v := by
  obtain ⟨al,ah,hl,hh,g,j⟩ := z
  refine ⟨al,by linarith,hl,?_,foot g,foot j⟩
  have l := abs_bound (a:=1-a) (b:=0.502) (by linarith) (by linarith)
  have r := pow_le_pow_left₀ (by linarith : 0≤h) hh 2
  linarith only [l,r]

theorem separated (z : Region a h x y u p q v) (ps : 1.007≤s)
    (g : fits (family a h x y u p q v) s c d) :
    0.05^2 < sq c d (family a h x y u p q v 4 - family a h x y u p q v 3) := by
  have e := opposite (chamber z) ps g
  obtain ⟨_,_,_,_,i,j⟩ := z
  unfold Near at i j
  have hd := abs_bound (a:=p-x) (b:=0.05) (by linarith) (by linarith)
  have he := abs_bound (a:=q-y) (b:=0.0133) (by linarith) (by linarith)
  have hT := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.16) (show 1.16≤u+v by linarith) 2
  linarith only [e,hd,he,hT]

theorem distinct (z : Region a h x y u p q v) (ps : 1.007≤s)
    (g : fits (family a h x y u p q v) s c d) :
    shot c d (family a h x y u p q v 4) ≠ shot c d (family a h x y u p q v 3) := by
  intro eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [shot] at a b
  have t := separated z ps g
  rw [sq,inner_sub_right,inner_sub_right,a,b,sub_self,sub_self] at t
  norm_num at t

theorem contrast (z : Region a h x y u p q v) :
    1.007224 ≤ number (hull (family a h x y u p q v)) ∧
    Passage13.sufficient (family a h x y u p q v) ∧
    ∀ c d : Space, fits (family a h x y u p q v) Origin.scale c d →
      0.008 < sq c d vertical ∧
      0.05^2 < sq c d (family a h x y u p q v 4 - family a h x y u p q v 3) := by
  have w := chamber z
  have ps : 1.007 ≤ Origin.scale := by linarith only [Origin.scale_interval.1]
  have cover : Core16.Covers a h x y u p q v := by
    obtain ⟨al,ah,hl,hh,k,l⟩ := z
    by_contra bad
    have r := Core16.localize (by linarith) w.ah (by linarith) (by linarith) (focus k) (focus l) bad
    linarith only [r.1,ah]
  refine ⟨Core16.lower cover,Core16.disk cover (by linarith only [w.hl]) w.low.ul,?_⟩
  exact fun _ _ f => ⟨obstruction w ps f,separated z ps f⟩

lemma exposed (m : Chamber a h x y u p q v) :
    Passage5.Extreme (family a h x y u p q v) := by
  let P := family a h x y u p q v
  let f (i : Fin 3) := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) i).toLinearMap
  let dirs : Vertex → Space →ₗ[ℝ] ℝ := ![-f 0,f 0,f 1,-f 2,f 2]
  intro i n
  have cmp (j : Fin 4) : dirs i (P (i.succAbove j)) < dirs i (P i) := by
    obtain ⟨l,r,t,_,⟨la,lb,lc,ld,z,_⟩,⟨ra,rb,rc,rd,w,_⟩⟩ := m
    fin_cases i <;> fin_cases j <;> norm_num [dirs,f,P,family,Fin.succAbove] <;> linarith
  have g : body (P ∘ i.succAbove) ⊆ {y | dirs i y < dirs i (P i)} :=
    convexHull_min (Set.range_subset_iff.mpr cmp) (convex_halfSpace_lt (dirs i).isLinear _)
  exact (lt_irrefl (dirs i (P i))) (g n)

theorem across (m : Chamber a h x y u p q v) (ps : 1.007≤s)
    (g : fits (family a h x y u p q v) s c d)
    (same : shot c d (family a h x y u p q v 4) = shot c d (family a h x y u p q v 3)) :
    0.008*(u+v)^2 < (p-x)^2+(q-y)^2 := by
  let X : Space := !₂[p-x,q-y,0]
  let Y : Space := family a h x y u p q v 4 - family a h x y u p q v 3
  have eq : Y-X=(u+v) • vertical := by
    ext i;fin_cases i <;> simp [Y,X,family,vertical,add_comm]
  have a1 : ⟪c,Y⟫=0 := by rw [inner_sub_right,sub_eq_zero];exact congrArg Prod.fst same
  have a2 : ⟪d,Y⟫=0 := by rw [inner_sub_right,sub_eq_zero];exact congrArg Prod.snd same
  have z := mul_lt_mul_of_pos_right (obstruction m ps g)
    (sq_pos_of_pos (add_pos m.low.ul m.up.ul))
  have step : sq c d X=sq c d vertical*(u+v)^2 := by
    have r : sq c d (Y-X)=sq c d X := by simp only [sq,inner_sub_right,a1,a2,zero_sub,neg_sq]
    rw [←r,eq];simp only [sq,real_inner_smul_right];ring
  obtain ⟨n,t,_⟩ := pythag g.1
  have r := t X
  rw [←real_inner_self_eq_norm_sq,Shadow9.dot X X] at r
  change sq c d X+_=(p-x)*(p-x)+(q-y)*(q-y)+0*0 at r
  linarith only [r,sq_nonneg ⟪n,X⟫,z,step]

#print axioms exposed
#print axioms across
#print axioms annulus
#print axioms contrast
#print axioms distinct
end Five.Add18
