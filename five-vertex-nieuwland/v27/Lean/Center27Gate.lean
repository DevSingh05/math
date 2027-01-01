import CamRegion
/-! Three first-order policies. Select any with nonnegative score.
Each edge may charge a different nonnegative multiple of that score. -/
namespace Five.Center27
open Tetra Tetra.Expansion FourVertex Cam
open Box7.Pack (Box)
set_option maxHeartbeats 5500000
set_option maxRecDepth 36000

/-- Endpoints and radii in millionths of the edge length. -/
def cell (i j k l r : ℤ) : Box :=
  ⟨![500000000000-r*1000000,866025400000-r*1000000,500000000000-r*1000000,
     288675135000-r*1000000,i*1000000,500000000000-r*1000000,
     288675135000-r*1000000,-l*1000000],
   ![500000000000+r*1000000,866025404000,500000000000+r*1000000,
     288675135000+r*1000000,j*1000000,500000000000+r*1000000,
     288675135000+r*1000000,-k*1000000]⟩

structure Plan where
  camera : Camera
  score : J
  fee : Vertex → Vertex → ℤ

def order (B : Box) := entry B 4 + entry B 7

def valid (B : Box) (p : Plan) :=
  admissible p.camera ∧ p.score.e=0 ∧ ∀ i k,
    0 ≤ p.fee i k ∧ 0 < low (edge B p.camera i k - con (p.fee i k)*p.score)
instance (B p) : Decidable (valid B p) := by unfold valid;infer_instance

noncomputable section
variable {B : Box} {P : Solid} {x : Shift} {p q r : Plan}

lemma value {z : J} {v : ℝ} (h : Has x z v) (u : cube x) (k : 0≤low z) : 0≤v := by
  have l : (0:ℝ)≤(z.c:ℝ)-size z-z.e := by unfold low at k;exact_mod_cast k
  linarith only [l,(abs_le.mp (h.control u)).1]

lemma positive {a : J} {v : ℝ} {i : ℤ} (u : cube x)
    (h : Has x a v) (e : p.score.e=0)
    (t : 0≤val x p.score) (ok : 0 ≤ i ∧ 0<low (a-con i*p.score)) : 0<v := by
  have y := h.sub ((Has.const i x).mul (Has.actual _ e x) u)
  exact lt_of_le_of_lt (mul_nonneg (by exact_mod_cast ok.1 : (0:ℝ) ≤ i) t)
    (sub_pos.mp (y.pos u ok.2))

theorem placement (u : cube x) (h : anchored B P x) (pass : valid B p)
    (tst : 0≤val x p.score) : Witness P 1.00722384 := by
  rw [show (1.00722384:ℝ)=(R:ℝ)/D by norm_num [R,D]]
  obtain ⟨⟨a,b,d,f,y,z⟩,ee,ok⟩ := pass
  let c := p.camera
  let U := Aim x c.host
  let W := Aim x c.plug
  have lu := camera_link (x:=x) a
  have lw := camera_link (x:=x) b
  have hp : 0 < den U := (den_link u lu).pos u y
  have pp : 0 < den W := (den_link u lw).pos u z
  let S := (fun i => view U (P (c.path i)))
  let t := ((M:ℝ)*D)⁻¹ • delta x c
  refine ⟨_,_,_,_,t,orthogonal U hp,orthogonal W pp,fun k => ?_⟩
  have sub : convexHull ℝ (Set.range S) ⊆ panel P (row (xx U) (den U)) (row (yy U) (den U)) :=
    convexHull_mono (Set.range_subset_iff.mpr fun i => ⟨c.path i,rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro i
  right
  refine ⟨c.next i,?_⟩
  have e : Related x c.shift (delta x c) := ⟨Has.actual _ d x,Has.actual _ f x⟩
  have k1 := side_link u (Has.const D x) (Has.const R x) (den_link u lu) (den_link u lw)
    e (project_link u lu (h (c.path i))) (project_link u lu (h (c.path (c.next i))))
    (project_link u lw (h k))
  have g := positive (p:=p) u k1 ee tst (ok i k)
  rw [proj_id _ _ _ hp,proj_id _ _ _ hp,proj_id _ _ _ pp] at g
  exact sign_id _ _ _ _ _ (by norm_num [M]) (by norm_num [D]) hp pp g

def covers (B : Box) := ∀ {P : Solid} {x : Shift},
    cube x → anchored B P x → 0≤P 3 2 + P 4 2 → Witness P 1.00722384

lemma ordered (h : anchored B P x) :
    Has x (order B) ((M:ℝ)*(P 3 2 + P 4 2)) := by
  rw [mul_add]
  have a : Has x (entry B 4) ((M:ℝ)*P 3 2) := h 3 2
  have b : Has x (entry B 7) ((M:ℝ)*P 4 2) := h 4 2
  exact a.add b

theorem single (p : Plan) (a : valid B p) (s : 0≤low (p.score-order B)) : covers B := by
  intro P x u h k
  have g := value ((Has.actual _ a.2.1 x).sub (ordered h)) u s
  exact placement u h a (le_trans (mul_nonneg (by norm_num [M]) k) (sub_nonneg.mp g))

def total (B : Box) (p q r : Plan) :=
    low (p.score+q.score+r.score-con 3*order B)

theorem trio (p q r : Plan) (a : valid B p) (b : valid B q) (c : valid B r)
    (s : 0≤total B p q r) : covers B := by
  intro P x u h k
  have g := value ((((Has.actual _ a.2.1 x).add (Has.actual _ b.2.1 x)).add
    (Has.actual _ c.2.1 x)).sub ((Has.const 3 x).mul (ordered h) u)) u s
  rcases le_or_gt 0 (val x p.score) with i|i
  · exact placement u h a i
  rcases le_or_gt 0 (val x q.score) with j|j
  · exact placement u h b j
  apply placement u h c
  norm_num [M] at g
  linarith only [i,j,g,k]

#print axioms placement
#print axioms single
#print axioms trio
end
end Five.Center27
