import Geo11Profile
/-! Apply the Rod.tilted-width construction at the improved constant. -/
noncomputable section
namespace Five.Geo11
open Tetra Tetra.Expansion Real FourVertex Rod
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000
def C (p q : ℝ) : Space := !₂[0,-q,p]
def B (p q : ℝ) (m : ℝ) : Space :=
  let r := √(m^2+1)
  !₂[-m/r,p/r,q/r]

lemma plug (p q : ℝ) (m : ℝ) (unit0 : p^2+q^2=1) : Ortho2 (C p q) (B p q m) := by
  have hp : 0 < √(m^2+1) := by positivity
  have r := sq_sqrt (by positivity : 0 ≤ m^2+1)
  simp only [Ortho2,C,B,Five.triple]
  split_ands <;> field_simp <;> nlinarith

lemma width1 (X Y Z : Data) (p q : ℝ) {h : ℝ}
    (disk : ∀ i, Y i^2 + Z i^2 ≤ h^2) (unit0 : p^2+q^2=1) (hp : 0 ≤ h) :
    ∀ i j, ⟪C p q,Flat.geom X Y Z i⟫-⟪C p q,Flat.geom X Y Z j⟫ ≤ 2*h := by
  have w (i : Vertex) : |⟪C p q,Flat.geom X Y Z i⟫| ≤ h := by
    simp only [C,Flat.geom,Five.triple]
    apply le_of_sq_le_sq _ hp
    rw [sq_abs]
    have e := congrArg (fun t : ℝ => t*(Y i^2+Z i^2)) unit0
    linarith only [e,disk i,sq_nonneg (p*Y i+q*Z i)]
  intro i j
  linarith only [(abs_le.mp (w i)).2,(abs_le.mp (w j)).1]

lemma width2 (X Y Z : Data) (p q : ℝ) {m D : ℝ} (pd : 0 < D)
    (law : ∀ i j, Rod.tilted X (Dot p q (Y,Z)) m i - Rod.tilted X (Dot p q (Y,Z)) m j ≤ 0.975*D) :
    ∀ i j, ⟪B p q m,Flat.geom X Y Z i⟫-⟪B p q m,Flat.geom X Y Z j⟫ ≤ 0.975*D := by
  have e (i : Vertex) : ⟪B p q m,Flat.geom X Y Z i⟫ = Rod.tilted X (Dot p q (Y,Z)) m i/√(m^2+1) := by
    simp only [B,Flat.geom,Five.triple,Dot,Rod.tilted,div_eq_mul_inv]
    ring
  intro i j
  rw [e,e,←sub_div]
  have r : 1 ≤ √(m^2+1) := Real.le_sqrt_of_sq_le (by nlinarith)
  apply (div_le_iff₀ (by linarith : 0 < √(m^2+1))).mpr
  nlinarith [law i j]


theorem from_widths (P : Solid) (a b c d : Space) (x l D h s : ℝ)
    (ph : Ortho2 a b) (pg : Ortho2 c d)
    (o : ((0,0):Plane) ∈ panel P a b) (r : ((1,0):Plane) ∈ panel P a b)
    (lo : (x,l) ∈ panel P a b) (hi : (x,l+D) ∈ panel P a b)
    (pos : 0 < D) (hp : 0 < h) (ps : 0<s) (sm : s*(0.975+2*h) ≤ 1)
    (u : ∀ i j, ⟪c,P i⟫-⟪c,P j⟫ ≤ 2*h)
    (v : ∀ i j, ⟪d,P i⟫-⟪d,P j⟫ ≤ 0.975*D) :
    Witness P s := by
  obtain ⟨i,_,yi⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪c,P i⟫) Finset.univ_nonempty
  obtain ⟨j,_,yj⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪d,P i⟫) Finset.univ_nonempty
  let α := 1-s*0.975
  let β := s*0.975
  have pa : 0 < α := by unfold α;linarith [mul_pos ps hp]
  have pb : 0 < β := by unfold β;positivity
  let t : Plane := (β*x-s*⟪c,P i⟫,β*l-s*⟪d,P j⟫)
  refine ⟨a,b,c,d,t,ph,pg,?_⟩
  intro n
  have fit := Rod.Seven.blend (convex_convexHull ℝ _) x l D (s*(⟪c,P n⟫-⟪c,P i⟫))
    (s*(⟪d,P n⟫-⟪d,P j⟫)) α β o r lo hi pos pa pb (by unfold α β;ring)
    (mul_nonneg ps.le (sub_nonneg.mpr (yi n (Finset.mem_univ _))))
    (by unfold α; linarith only [mul_le_mul_of_nonneg_left (u n i) ps.le,sm])
    (mul_nonneg ps.le (sub_nonneg.mpr (yj n (Finset.mem_univ _))))
    (by unfold β; linarith only [mul_le_mul_of_nonneg_left (v n j) ps.le])
  have e : s • shot c d (P n)+t =
      (β*x+s*(⟪c,P n⟫-⟪c,P i⟫),β*l+s*(⟪d,P n⟫-⟪d,P j⟫)) := by
    ext <;> simp [t,shot] <;> ring
  rw [e]
  exact fit

theorem injective (X Y Z : Data) (inj : Function.Injective X) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0) (z0 : Z 0=0) (z1 : Z 1=0)
    (hy : 0<Y 2) (l : ∀ i, 0≤X i) (u : ∀ i, X i≤1)
    (s : ℝ) (ps : 0 < s) (sm : s*(0.975+2*Y 2) ≤ 1)
    (disk : ∀ i, Y i^2+Z i^2 ≤ Y 2^2)
    (full : (interior (hull (Flat.geom X Y Z))).Nonempty) :
    s ≤ number (hull (Flat.geom X Y Z)) := by
  obtain ⟨c,d,D,i,j,k,t,vv,p,g,q,a⟩ := profile (Z:=Z) inj x0 x1 y0 y1 hy l u
  obtain ⟨m,f⟩ := tilt a (by linarith)
  obtain ⟨b,r,w⟩ := shadow_height X Y Z p g q
  let b0 := H (res Y i j k t) (res Z i j k t) D
  have u := corner (P:=Flat.geom X Y Z) (a:=A) (b:=b0) 0
  have v := corner (P:=Flat.geom X Y Z) (a:=A) (b:=b0) 1
  have g : shot A b0 (Flat.geom X Y Z 0) = (0,0) := by
    simp [shot,A,H,b0,Flat.geom,Five.triple,x0,y0,z0]
  have k1 : shot A b0 (Flat.geom X Y Z 1) = (1,0) := by
    simp only [shot,A,H,b0,Flat.geom,Five.triple,x1,y1,z1];norm_num
  rw [g] at u;rw [k1] at v
  exact lower full ps (from_widths _ _ _ _ _ _ _ _ _ _
    (host p q) (plug c d m vv) u v r w p hy ps sm (width1 X Y Z c d disk vv hy.le) (width2 X Y Z c d p f))

#print axioms injective
end Five.Geo11
