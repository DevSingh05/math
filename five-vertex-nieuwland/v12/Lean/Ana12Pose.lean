import Passage11

/-! A moving camera sharing the whole host base after enlargement.
The shadows of its endpoints agree exactly. Only the three remaining
points have to be tested. -/
noncomputable section
namespace Five.Ana12
open Tetra Tetra.Expansion FourVertex Cells
open scoped RealInnerProductSpace
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000

def S : ℝ := 2509/2491
def d : ℝ := 300/2491
def c : ℝ := 94977919/105022081
def s : ℝ := 44820000/105022081
def K : ℝ := d*s
def J : ℝ := d*c
def L : ℝ := S*c
def M : ℝ := S*s

def X (x y z : ℝ) := x+K*y-J*z
def Y (y z : ℝ) := L*y+M*z

def left (e f g : Space) := S⁻¹ • (e+K • f-J • g)
def up (f g : Space) := S⁻¹ • (L • f+M • g)

theorem camera {e f g : Space} (a : Ortho2 e f) (b : Ortho2 e g)
    (p : ⟪f,g⟫ = 0) : Ortho2 (left e f g) (up f g) := by
  have r : ⟪f,e⟫ = 0 := by rw [real_inner_comm,a.2.2]
  have t : ⟪g,e⟫ = 0 := by rw [real_inner_comm,b.2.2]
  have u : ⟪g,f⟫ = 0 := by rw [real_inner_comm,p]
  simp only [Ortho2,left,up,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,a.1,a.2.1,b.2.1,a.2.2,b.2.2,p,r,t,u]
  norm_num [S,K,J,L,M,d,c,s]

lemma projection (e f g v : Space) :
    S • shot (left e f g) (up f g) v =
      (X ⟪e,v⟫ ⟪f,v⟫ ⟪g,v⟫,Y ⟪f,v⟫ ⟪g,v⟫) := by
  have h : S ≠ 0 := by norm_num [S]
  ext <;> simp only [shot,left,up,X,Y,inner_sub_left,inner_add_left,real_inner_smul_left,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

def inside (a h x y z : ℝ) := 0 ≤ Y y z ∧ a*Y y z ≤ h*X x y z ∧
   h*X x y z+(1-a)*Y y z ≤ h

theorem apex {a h : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2) (h0 : 0<h) (h1 : h ≤ 0.8661) :
    inside a h a h 0 := by
  have p := mul_nonneg a0 h0.le
  have q := mul_le_mul_of_nonneg_right a1 h0.le
  have r := mul_le_mul_of_nonneg_right h1 h0.le
  unfold inside X Y
  norm_num [L,K,J,M,S,d,c,s]
  constructor
  · positivity
  constructor
  · nlinarith only [p,sq_nonneg h]
  linarith only [q,r,h0]

def strip (x : Cells.E) (u : ℝ) :=
   inside (x 0) (x 1) (x 2) (x 3) (u*x 4) ∧ inside (x 0) (x 1) (x 5) (x 6) (u*x 7)

lemma span {x : Cells.E} (m : Zone.Reduced x) : x 1 ≤ 0.8661 := by
  have k := m.1.2.2.2 1 2
  have z := pow_le_pow_left₀ (dist_nonneg (x:=geom x 1) (y:=geom x 2)) k 2
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq] at z
  rw [Shadow9.dot] at z
  simp [geom, data] at z
  nlinarith [m.2.1.2]

theorem fit {x : Cells.E} (m : Zone.Reduced x) {u : ℝ} (sign : u^2=1)
    (k : strip x u) : Witness (geom x) S := by
  let e : Space := !₂[1,0,0]
  let f : Space := !₂[0,1,0]
  let g : Space := !₂[0,0,u]
  have host : Ortho2 e f := by simp only [Ortho2,e,f,Five.triple];norm_num
  have a : Ortho2 e g := by simp only [Ortho2,e,g,Five.triple];norm_num;nlinarith
  have p : ⟪f,g⟫ = 0 := by norm_num [f,g,Five.triple]
  refine ⟨e,f,left e f g,up f g,0,host,camera host a p,?_⟩
  have coords (i : Vertex) : ⟪e,geom x i⟫=ix x 0 i ∧ ⟪f,geom x i⟫=ix x 1 i ∧
      ⟪g,geom x i⟫=u*ix x 2 i := by
    rw [geom_eq];norm_num [e,f,g,Flat.geom,Five.triple]
  have z (i : Vertex) : (ix x 0 i,ix x 1 i) ∈ panel (geom x) e f := by
    simpa only [shot,(coords i).1,(coords i).2.1] using (Five.corner (P:=geom x) (a:=e) (b:=f) i)
  have ph : 0<x 1 := by linarith only [m.2.2.1.1]
  have all (i : Vertex) : inside (x 0) (x 1) (ix x 0 i) (ix x 1 i) (u*ix x 2 i) := by
    fin_cases i
    · norm_num [ix,data,inside,X,Y];linarith
    · norm_num [ix,data,inside,X,Y];linarith
    · simpa [ix,data] using apex m.2.1.1 m.2.1.2 ph (span m)
    · exact k.1
    exact k.2
  intro i
  rw [add_zero,projection,(coords i).1,(coords i).2.1,(coords i).2.2]
  obtain ⟨w,h,r⟩ := all i
  apply triangle (convex_convexHull ℝ _) _ _ _ (z 0) (z 1) (z 2)
  · simpa [area,ix,data] using ph
  · simpa [area,ix,data] using w
  · change 0 ≤ area (1,0) (x 0,x 1) _
    unfold area
    dsimp
    linarith only [r]
  change 0 ≤ area (x 0,x 1) (0,0) _
  unfold area
  dsimp
  linarith only [h]

theorem exclude {x : Cells.E} (m : Zone.Reduced x) {u : ℝ} (sign : u^2=1)
    (k : strip x u) : S ≤ number (hull (geom x)) ∧ passes (hull (geom x)) Origin.scale := by
  have f := Box7.genuine m.1
  have g := Five.lower f (by norm_num [S]) (fit m sign k)
  refine ⟨g,Uniform.passes_below f (by linarith only [Origin.scale_interval.1]) ?_⟩
  apply lt_of_lt_of_le _ g
  unfold S; linarith only [Origin.scale_interval.2]
#print axioms exclude
end Five.Ana12
