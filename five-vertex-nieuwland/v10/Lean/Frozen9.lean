import TiltSample

/-! Three balanced linear functionals exclude every common translation
for a prescribed pair of cameras, without requiring a polygon order. -/
namespace Five.Cam.Frozen
open Tetra FourVertex Cells
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

abbrev Normal := ℤ × ℤ
abbrev Tuple := Fin 8 → ℤ
abbrev Index := Fin 3

def vector (q : Tuple) : Vertex → V ℤ :=
  ![![0,0,0],![1000000000000,0,0],![q 0,q 1,0],![q 2,q 3,q 4],![q 5,q 6,q 7]]
def freeze (a : Q J) : Q ℤ := fun i => (a i).c
def score (q : Tuple) (a : Q ℤ) (w : Normal) (i : Vertex) : ℤ :=
  let p := project a (vector q i)
  w.1 * p.1 + w.2 * p.2

structure Cert where
  w : Index → Normal
  top : Index → Vertex
  bottom : Index → Vertex

def total (q : Tuple) (a : Q ℤ) (w : Index → Normal) (j : Index → Vertex) :=
  score q a (w 0) (j 0) + score q a (w 1) (j 1) + score q a (w 2) (j 2)

/-- The negative test uses a lower scale than the successful fit. -/
def cut : ℤ := 100722369

def checked (q : Tuple) (a b : Q ℤ) (d : Cert) : Prop :=
  0 < den a ∧ 0 < den b ∧
  (d.w 0).1 + (d.w 1).1 + (d.w 2).1 = 0 ∧
  (d.w 0).2 + (d.w 1).2 + (d.w 2).2 = 0 ∧
  (∀ j i, score q a (d.w j) i ≤ score q a (d.w j) (d.top j)) ∧
  0 < total q b d.w d.bottom ∧
  D * den b * total q a d.w d.top < cut * den a * total q b d.w d.bottom

instance (q a b d) : Decidable (checked q a b d) := by unfold checked;infer_instance

noncomputable section
def shape (q : Tuple) : Solid := geom (grid 1000000000000 q)
def lift (a : Q ℤ) : Q ℝ := fun i => (a i : ℝ)
def eval (w : Normal) (p : Plane) := (w.1:ℝ)*p.1 + (w.2:ℝ)*p.2

lemma at_zero (a : Q J) : Aim 0 a = lift (freeze a) := by
  funext i
  simp [Aim,freeze,lift,val,part]

lemma den_cast (a : Q ℤ) : ((den a:ℤ):ℝ) = den (lift a) := by simp [den,lift]

lemma proj_cast (a : Q ℤ) (q : Tuple) (i : Vertex) :
    let p := project a (vector q i)
    ((p.1:ℝ),(p.2:ℝ)) = project (lift a) (fun k => (vector q i k : ℝ)) := by
  simp [project,lift,xx,yy,dot,twice]

lemma vec_id (q : Tuple) (i : Vertex) :
    (fun k => (vector q i k : ℝ)) = fun k => (1000000000000:ℝ) * shape q i k := by
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [vector,shape,geom,grid,data] <;> ring

lemma score_cast (q : Tuple) (a : Q ℤ) (pa : 0 < den a) (w : Normal) (i : Vertex) :
    (score q a w i:ℝ) =
      (1000000000000:ℝ) * den (lift a) * eval w (view (lift a) (shape q i)) := by
  have f := proj_cast a q i
  have d : 0 < den (lift a) := by rw [←den_cast];exact_mod_cast pa
  rw [vec_id,proj_id _ _ _ d] at f
  have t := congrArg (eval w) f
  simp only [eval,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at t
  simp only [score,Int.cast_add,Int.cast_mul]
  rw [t]
  unfold eval
  ring

lemma support {Y : Vertex → Plane} {i : Vertex} {w : Normal}
    (h : ∀ j, eval w (Y j) ≤ eval w (Y i)) {x : Plane}
    (m : x ∈ convexHull ℝ (Set.range Y)) : eval w x ≤ eval w (Y i) := by
  have c : Convex ℝ {p : Plane | eval w p ≤ eval w (Y i)} := by
    intro a ha b hb r s hr hs eqn
    change eval w a ≤ _ at ha
    change eval w b ≤ _ at hb
    change eval w _ ≤ _
    calc
      _ = r*eval w a + s*eval w b := by
          simp only [eval,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul];ring
      _ ≤ r*eval w (Y i)+s*eval w (Y i) := add_le_add
          (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hb hs)
      _ = _ := by rw [←add_mul,eqn,one_mul]
  exact convexHull_min (Set.range_subset_iff.mpr h) c m

def sumVal (q : Tuple) (a : Q ℤ) (w : Index → Normal) (v : Index → Vertex) : ℝ :=
  let f := fun j => eval (w j) (view (lift a) (shape q (v j)))
  f 0 + f 1 + f 2

lemma total_cast (q : Tuple) (a : Q ℤ) (pa : 0 < den a) (w : Index → Normal) (v : Index → Vertex) :
    (total q a w v:ℝ) = 1000000000000 * den (lift a) * sumVal q a w v := by
  simp only [total,Int.cast_add,score_cast q a pa,sumVal,mul_add]

lemma eval_add (w : Normal) (s : ℝ) (x y : Plane) :
    eval w (s • x + y) = s * eval w x + eval w y := by
  simp only [eval,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

lemma zero (w : Index → Normal)
    (x : (w 0).1 + (w 1).1 + (w 2).1 = 0) (y : (w 0).2 + (w 1).2 + (w 2).2 = 0) (t : Plane) :
    eval (w 0) t + eval (w 1) t + eval (w 2) t = 0 := by
  have x' := (Int.cast_eq_zero (α:=ℝ)).mpr x
  have y' := (Int.cast_eq_zero (α:=ℝ)).mpr y
  push_cast at x' y'
  unfold eval
  linear_combination t.1*x'+t.2*y'

theorem obstruction {q : Tuple} {a b : Q ℤ} {d : Cert} (h : checked q a b d)
    {s : ℝ} (big : (cut:ℝ)/D ≤ s) (t : Plane) :
    ¬ ∀ i, s • view (lift b) (shape q i) + t ∈
      convexHull ℝ (Set.range (fun j => view (lift a) (shape q j))) := by
  intro all
  obtain ⟨pa,pb,e,f,m,p,k⟩ := h
  have ua : 0 < den (lift a) := by rw [←den_cast];exact_mod_cast pa
  have ub : 0 < den (lift b) := by rw [←den_cast];exact_mod_cast pb
  have m' (i : Index) (j : Vertex) :
      eval (d.w i) (view (lift a) (shape q j)) ≤
        eval (d.w i) (view (lift a) (shape q (d.top i))) := by
    have g := (Int.cast_le (R:=ℝ)).mpr (m i j)
    rw [score_cast _ _ pa,score_cast _ _ pa] at g
    exact le_of_mul_le_mul_left g (by positivity)
  have bounds (j : Index) :
      s*eval (d.w j) (view (lift b) (shape q (d.bottom j))) + eval (d.w j) t ≤
        eval (d.w j) (view (lift a) (shape q (d.top j))) := by
    rw [←eval_add]
    exact support (Y:=fun i => view (lift a) (shape q i)) (m' j) (all _)
  have hi : s * sumVal q b d.w d.bottom ≤ sumVal q a d.w d.top := by
    dsimp only [sumVal]
    linarith only [bounds 0,bounds 1,bounds 2,zero _ e f t]
  have lo := (Int.cast_lt (R:=ℝ)).mpr k
  simp only [Int.cast_mul,total_cast _ a pa,total_cast _ b pb,den_cast] at lo
  have low : (D:ℝ) * sumVal q a d.w d.top < cut * sumVal q b d.w d.bottom := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1000000000000:ℝ)*den (lift a)*den (lift b) by positivity)
    linarith only [lo]
  have pd : (0:ℝ) < D := by norm_num [D]
  have pos : (0:ℝ) < sumVal q b d.w d.bottom := by
    have g := (Int.cast_pos (R:=ℝ)).mpr p
    rw [total_cast _ _ pb] at g
    exact pos_of_mul_pos_right g (by positivity)
  have w := (div_le_iff₀ pd).mp big
  linarith only [low,mul_le_mul_of_nonneg_left hi pd.le,mul_le_mul_of_nonneg_right w pos.le]

#print axioms obstruction
end
end Five.Cam.Frozen
