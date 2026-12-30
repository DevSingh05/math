import Offset14View
noncomputable section
namespace Five.Offset14
open Tetra Tetra.Expansion FourVertex Real
open Ana12 (A B T model)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 29000
variable {x y u v a h b d e l : ℝ}

theorem witness (g : Data x y u v h b a) :
    Witness (form x y h u v b) s := by
  obtain ⟨d,e,n,f⟩ := host g.large g.px g.py g.norm g.next
  obtain ⟨l,k,z₀,z₁⟩ := pair g n f
  let D := delta h x y l
  let v0 := scale h x y
  let A := form x y h u v b
  let V := rise h x y l
  let U := flat h y
  have bound : 0 ≤ v0 ∧ v0 ≤ 1 := by
    refine ⟨by unfold v0 scale;positivity,inv_le_one_of_one_le₀ ?_⟩
    apply Real.le_sqrt_of_sq_le
    simp only [one_pow,le_add_iff_nonneg_right]
    positivity
  refine ⟨lens d e,Shape13.zrow,U,v0 • V,(D.1,v0*D.2),ray n,frame g k,?_⟩
  intro i
  have cv : Convex ℝ (plate x y h u v b d e) := convex_convexHull ℝ _
  let p := s • shot U V (A i) + D
  obtain ⟨p1,p2,p3⟩ := projected g n k z₀ z₁ i
  have pm : p ∈ plate x y h u v b d e := p1
  obtain ⟨er,el,_⟩ := endpoints x y h u v b n
  have d0 := hor cv (by norm_num [m,r] : -m<r) el er (t:=p.1) ⟨p2,p3⟩
  have q0 := cv d0 pm (sub_nonneg.mpr bound.2) bound.1 (by ring)
  change s • shot U (v0 • V) (A i)+(D.1,v0*D.2) ∈ plate x y h u v b d e
  rw [show s • shot U (v0 • V) (A i)+(D.1,v0*D.2)=(1-v0) • ((p.1,0):Plane) + v0 • p by
    ext <;> simp [p,shot,real_inner_smul_left] <;> ring]
  exact q0

private def axes (p q t e : ℝ) : Space →ₗ[ℝ] Space where
  toFun v := !₂[t*(p*v 0-q*v 1),q*v 0+p*v 1,e*v 2]
  map_add' x y := by ext i;fin_cases i <;> norm_num <;> ring
  map_smul' c x := by ext i;fin_cases i <;> norm_num <;> ring
private lemma iso {p q t e : ℝ} (a : Ana12.allowed p q) (sg : t^2=1) (z : e^2=1)
    (v : Space) : ‖axes p q t e v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  congr 1
  norm_num [axes,Real.norm_eq_abs,sq_abs,mul_pow,sg,z]
  linarith only [Ana12.polar a (v 0) (v 1)]

private def motion {p q t e : ℝ} (a : Ana12.allowed p q) (sg : t^2=1) (z : e^2=1) :
   Motion :=
  let K : Space →ₗᵢ[ℝ] Space := ⟨axes p q t e,iso a sg z⟩
  (K.toLinearIsometryEquiv rfl).toAffineIsometryEquiv

private lemma row {p q t e : ℝ} (a : Ana12.allowed p q) (sg : t^2=1) (z : e^2=1)
    (v : Space) :
    motion a sg z v = !₂[t*(p*v 0-q*v 1),q*v 0+p*v 1,e*v 2] := rfl

private lemma equator {p q t e : ℝ} (a : Ana12.allowed p q) (sg : t^2=1) (z : e^2=1) :
    {motion a sg z A,motion a sg z B,motion a sg z Ana12.C} = ({A,B,Ana12.C} : Set Space) := by
  have f (v : Space) := row a sg z v
  have tt : t=1 ∨ t= -1 := by
    rcases mul_eq_zero.mp (show (t-1)*(t+1)=0 by linarith) with l|l
    · left;linarith
    right;linarith
  rw [f,f,f]
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases tt with rfl|rfl <;>
    apply Set.ext <;> intro b <;> simp [A,B,Ana12.C,div_eq_mul_inv] <;>
    ring_nf <;> norm_num [Ana12.t_sq] <;> aesop

lemma range5 (P : Solid) : Set.range P = insert (P 3) (insert (P 4) {P 0,P 1,P 2}) := by
  ext z
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem directional (se : e^2=1) (pa : 0<a) (sa : a≤0.055)
    (rad : x^2+y^2=a^2) (oth : u^2+v^2≤a^2) (lo : 1.095≤h) (hi : h≤1.118)
    (near : h-0.04*a≤b) (top : b≤1.12) (room : Room a h) :
    s ≤ number (hull (model e x y h u v b)) := by
  obtain ⟨p,q,f,g⟩ := Ana12.choose_side (x:=-x) (y:=-y) (r:=a) (by rwa [neg_sq,neg_sq])
  obtain ⟨t,ts,tp⟩ : ∃ t : ℝ, t^2=1 ∧ 0 ≤ t*(p*x-q*y) := by
    rcases le_total 0 (p*x-q*y) with u|u
    · exact ⟨1,by norm_num,by linarith⟩
    exact ⟨-1,by norm_num,by linarith⟩
  let X := t*(p*x-q*y)
  let Y := -(q*x+p*y)
  let L := t*(p*u-q*v)
  let V := q*u+p*v
  have kt : Data X Y L V h b a := by
    refine ⟨pa,sa,tp,by unfold Y;linarith only [g],?_,?_,lo,hi,near,top,room⟩
    · unfold X Y;rw [mul_pow,ts,one_mul,neg_sq,Ana12.polar f,rad]
    unfold L V;rw [mul_pow,ts,one_mul,Ana12.polar f];exact oth
  have h1 : s ≤ number (hull (form X Y h L V b)) :=
    Five.lower (Ana12.full (by norm_num : (1:ℝ)^2=1) (by linarith : 0<h))
      (by norm_num [s]) (witness kt)
  let M := motion f ts se
  have eq : Set.range (M ∘ model e x y h u v b) = Set.range (form X Y h L V b) := by
    rw [range5,range5]
    change insert (M !₂[x,y,-e*h]) (insert (M !₂[u,v,e*b]) {M A,M B,M Ana12.C}) =
      insert !₂[X,-Y,-(1:ℝ)*h] (insert !₂[L,V,(1:ℝ)*b] ({A,B,Ana12.C} : Set Space))
    unfold M
    rw [equator,row,row]
    simp [X,Y,L,V,←mul_assoc,←sq,se]
  have rebase := Move.rebase M (by norm_num : (1:ℝ)≠0) (model e x y h u v b)
  simp only [one_smul] at rebase
  rw [hull,←eq] at h1
  exact h1.trans_eq rebase
#print axioms directional
end Five.Offset14
