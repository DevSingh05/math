import CamFrame
namespace Five.Cam
open Tetra Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 43000

variable {K : Type} [Mul K] [Add K] [Sub K]

def coord (d r b u v i p : K) := d*i*v-(r*p*u+b*u*v)
def side (d r : K) (u v : K) (b : K × K) (i j p : K × K) :=
  coord d r b.1 u v i.1 p.1 * (j.2-i.2) -
  coord d r b.2 u v i.2 p.2 * (j.1-i.1)
def project (q : Q K) (a : V K) : K × K := (dot (xx q) a,dot (yy q) a)

noncomputable section
def Related (x : Shift) (a : J × J) (p : Plane) :=
  Has x a.1 p.1 ∧ Has x a.2 p.2
lemma project_link {x : Shift} (k : cube x) {q : Q J} {g : Q ℝ}
    {a : V J} {p : V ℝ} (h : link x q g) (u : link x a p) :
    Related x (project q a) (project g p) :=
  ⟨dot_link k (xx_link k h) u,dot_link k (yy_link k h) u⟩

lemma coord_link {x : Shift} (k : cube x) {a b c d e f g : J} {A B C D E F G : ℝ}
    (ha : Has x a A) (hb : Has x b B) (hc : Has x c C)
    (hd : Has x d D) (he : Has x e E) (hf : Has x f F) (hg : Has x g G) :
    Has x (coord a b c d e f g) (coord A B C D E F G) :=
  ((ha.mul hf k).mul he k).sub (((hb.mul hg k).mul hd k).add ((hc.mul hd k).mul he k))

lemma side_link {x : Shift} (k : cube x)
    {d r u v : J} {D R U W : ℝ} {b i j p : J × J} {B I T P : Plane}
    (hd : Has x d D) (hr : Has x r R) (hu : Has x u U) (hv : Has x v W)
    (hb : Related x b B) (hi : Related x i I) (hj : Related x j T) (hp : Related x p P) :
    Has x (side d r u v b i j p) (side D R U W B I T P) :=
  ((coord_link k hd hr hb.1 hu hv hi.1 hp.1).mul (hj.2.sub hi.2) k).sub
    ((coord_link k hd hr hb.2 hu hv hi.2 hp.2).mul (hj.1.sub hi.1) k)

def view (q : Q ℝ) (a : Space) := shot (row (xx q) (den q)) (row (yy q) (den q)) a

lemma proj_id (q : Q ℝ) (a : Space) (m : ℝ) (h : 0 < den q) :
    project q (fun i => m*a i) = (m*den q) • view q a := by
  exact Prod.ext ((real_dot (xx q) (den q) a m).resolve_right h.ne')
    ((real_dot (yy q) (den q) a m).resolve_right h.ne')

lemma sign_id (I T P B : Plane) {m d u v : ℝ} (r : ℝ)
    (hm : 0 < m) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (good : 0 < side d r u v B ((m*u) • I) ((m*u) • T) ((m*v) • P)) :
    0 < Box7.area (I - ((r/d) • P + (m*d)⁻¹ • B)) (T - ((r/d) • P + (m*d)⁻¹ • B)) := by
  let t := (r/d) • P + (m*d)⁻¹ • B
  have eq : side d r u v B ((m*u) • I) ((m*u) • T) ((m*v) • P) =
      (m*d*u*v)*(m*u) * Box7.area (I-t) (T-t) := by
    simp only [side,coord,t,Box7.area,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    ring
  rw [eq] at good
  exact pos_of_mul_pos_right good (by positivity)

#print axioms sign_id
end
end Five.Cam
