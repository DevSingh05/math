import Weights24
/-! The optimal inner region has five exposed vertices. -/
noncomputable section
namespace Five.Weights24.Shape
open Tetra FourVertex Real
open Segment23 (aperture)
open Panel13 (pay)
set_option maxHeartbeats 8500000
set_option maxRecDepth 36000

def tip (t l : ℝ) : Plane := ((1-l)/2,(30+t)/40*(1-l))
def shift (t l : ℝ) : Plane := l • chord t
def vertices (t l : ℝ) : Vertex → Plane :=
  ![0,(1-l,0),(1-l,0)+shift t l,tip t l+shift t l,tip t l]
def face (t l : ℝ) := convexHull ℝ (Set.range (vertices t l))
def directions (t : ℝ) : Vertex → Plane := ![(-1,0),(t,-280),(1,0),(0,1),(-1,1)]

variable {t l : ℝ}

lemma expose (p : 0<t) (h : t≤1) (u : 0<l) (v : l<1) (i j : Vertex) (n : j≠i) :
    pay (directions t i) (vertices t l j)<pay (directions t i) (vertices t l i) := by
  have b := mul_pos (sub_pos.mpr v) p
  have a := mul_pos u p
  have c := mul_le_mul_of_nonneg_left h u.le
  have d := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr v.le)
  fin_cases i <;>fin_cases j <;>
    first | exact False.elim (n rfl) | norm_num [vertices,tip,shift,chord,directions,pay]
  all_goals linarith only [p,h,u,v,a,b,c,d]

lemma extreme (p : 0<t) (h : t≤1) (u : 0<l) (v : l<1) (i : Vertex) :
    vertices t l i ∉ convexHull ℝ (vertices t l '' {j | j≠i}) := by
  let L := (directions t i).1 • LinearMap.fst ℝ ℝ ℝ+(directions t i).2 • LinearMap.snd ℝ ℝ ℝ
  have k : convexHull ℝ (vertices t l '' {j | j≠i}) ⊆
      {v | L v < L (vertices t l i)} := by
    apply convexHull_min _ (convex_halfSpace_lt L.isLinear _)
    rintro _ ⟨j,hj,rfl⟩
    exact expose p h u v i j hj
  intro bad
  exact (lt_irrefl (L (vertices t l i))) (k bad)

lemma convex (a h l : ℝ) (D : Plane) : Convex ℝ (aperture a h l D) := by
  rintro x ⟨r,p,q,hi⟩ y ⟨s,i,j,hj⟩ m n u v g
  refine ⟨m*r+n*s,add_nonneg (mul_nonneg u p) (mul_nonneg v i),?_,?_⟩
  · linarith only [congrArg (fun z => z*l) g,mul_le_mul_of_nonneg_left q u,mul_le_mul_of_nonneg_left j v]
  dsimp only at hi hj ⊢
  rw [show m • x+n • y-(m*r+n*s) • D=m • (x-r • D)+n • (y-s • D) by module]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg u hi.1) (mul_nonneg v hj.1),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hi.2.1 u,mul_le_mul_of_nonneg_left hj.2.1 v]
  linarith only [mul_le_mul_of_nonneg_left hi.2.2 u,mul_le_mul_of_nonneg_left hj.2.2 v,
    congrArg (fun t => t*(h*(1-l))) g]

lemma included (p : 0<t) (u : 0<l) (v : l<1) :
    face t l ⊆ aperture (1/2) ((30+t)/40) l (chord t) := by
  apply convexHull_min _ (convex _ _ _ _)
  rintro _ ⟨i,rfl⟩
  let w : Vertex → ℝ := ![0,0,l,l,0]
  have q := mul_pos (show 0<30+t by linarith) (sub_pos.mpr v)
  refine ⟨w i,?_,?_,?_⟩
  all_goals fin_cases i <;> norm_num [w,vertices,tip,shift,chord]
  all_goals split_ands <;> linarith only [q,u,v]

lemma triangle (p : 0<t) (v : l<1) (Z : Plane) (m : Z∈face t l)
    (b : (1-l,0)+Z ∈ face t l) (c : tip t l+Z ∈ face t l)
    (W : Plane) (good : 0≤W.2 ∧ (1/2)*W.2≤(30+t)/40*W.1 ∧
      (30+t)/40*W.1+(1-1/2)*W.2≤(30+t)/40*(1-l)) : W+Z ∈ face t l := by
  have e := sub_pos.mpr v
  have h : 0<30+t := by linarith
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ m b c
  all_goals simp only [tip,area,Prod.fst_add,Prod.snd_add]
  · linarith only [mul_pos (mul_pos e e) h]
  · linarith only [mul_nonneg e.le good.1]
  · linarith only [mul_le_mul_of_nonneg_left good.2.2 e.le]
  linarith only [mul_le_mul_of_nonneg_left good.2.1 e.le]

lemma equal (p : 0<t) (u : 0<l) (v : l<1) :
    aperture (1/2) ((30+t)/40) l (chord t)=face t l := by
  refine Set.Subset.antisymm ?_ (included p u v)
  have cv : Convex ℝ (face t l) := convex_convexHull ℝ _
  have e (i : Vertex) : vertices t l i∈face t l :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have k : 0<1-l := sub_pos.mpr v
  have h : 0<30+t := by linarith
  have z : shift t l∈face t l := by
    apply Five.triangle cv _ _ _ (e 0) (e 2) (e 3)
    all_goals norm_num [area,vertices,shift,tip,chord]
    all_goals linarith only [mul_pos (mul_pos k k) h,mul_pos (mul_pos k u) p,mul_pos k u,mul_pos (mul_pos k u) h]
  rintro Z ⟨w,a,b,m⟩
  let W := Z-w • chord t
  have g : W∈face t l := by
    have d : (0:Plane)∈face t l := e 0
    have i : (1-l,0)+0∈face t l := by rw [add_zero];exact e 1
    have j : tip t l+0∈face t l := by rw [add_zero];exact e 4
    simpa only [add_zero] using triangle p v 0 d i j W m
  have q := triangle p v _ z (e 2) (e 3) W m
  have eq : Z=(1-w/l) • W+(w/l) • (W+shift t l) := by
    rw [smul_add,show (w/l) • shift t l=w • chord t by
      unfold shift;rw [smul_smul,div_mul_cancel₀ w u.ne']]
    unfold W
    module
  rw [eq]
  exact cv g q (sub_nonneg.mpr ((div_le_iff₀ u).mpr (by simpa using b)))
    (div_nonneg a u.le) (by ring)

theorem pentagon (p : 0<t) (h : t≤1) :
    aperture (1/2) ((30+t)/40) (mass t) (chord t) = face t (mass t) ∧
    Pair23.exposed (vertices t (mass t)) := by
  obtain ⟨a,b⟩ := contracted p h
  have u : 0<mass t := by unfold mass;linarith
  have v : mass t<1 := by unfold mass;linarith
  exact ⟨equal p u v,extreme p h u v⟩
#print axioms pentagon
end Five.Weights24.Shape
