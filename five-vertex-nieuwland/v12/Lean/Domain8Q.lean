import ZoneNormal
namespace Five.Atlas
open Box7 Box7.Pack Tetra FourVertex Cells Meter Passage5
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000

def N : ℕ := 1000000000000
def R : ℚ := 1.00722384
def outer : Box :=
  ⟨![0,3846153845,0,-867000000000,1886792451,0,-867000000000,-867000000000],
   ![500000000000,867000000000,1000000000000,867000000000,867000000000,
     1000000000000,867000000000,867000000000]⟩

def order (q : Node) : Prop :=
  |q 7| ≤ q 4+2 ∧ q 3^2+q 4^2 ≤ (q 1+3)^2 ∧ q 6^2+q 7^2 ≤ (q 1+3)^2
instance (q) : Decidable (order q) := by unfold order;infer_instance

noncomputable section
def close (x : Cells.E) (q : Node) :=
  dist (geom (grid N q)) (geom x) < 0.87*(1/(N:ℝ))

lemma error {x : Cells.E} {q : Node} (d : close x q) (i : Fin 8) :
    |(q i:ℝ) - 1000000000000*x i| < 0.87 := by
  have w (j : Vertex) (k : Fin 3) :
      |geom (grid N q) j k-geom x j k| < 0.87*(1/(N:ℝ)) := by
    have a := (dist_le_pi_dist _ _ j).trans_lt (show dist (geom (grid N q)) (geom x) < _ from d)
    rw [dist_eq_norm] at a
    have b := ((geom (grid N q) j-geom x j).norm_apply_le k).trans_lt a
    rw [Real.norm_eq_abs] at b
    exact b
  have t : |grid N q i - x i| < 0.87*(1/(N:ℝ)) := by
    fin_cases i
    · exact w 2 0
    · exact w 2 1
    · exact w 3 0
    · exact w 3 1
    · exact w 3 2
    · exact w 4 0
    · exact w 4 1
    · exact w 4 2
  norm_num [grid,N,abs_lt] at t
  rw [abs_lt];constructor <;> linarith

theorem reduced {x : Cells.E} {q : Node} (h : Zone.Reduced x) (d : close x q) :
    InBox q outer := by
  obtain ⟨_,a,b,c,g,j,k,l,m⟩ := h
  have w (v : ℝ) (z : ℝ) (e : v^2+z^2 ≤ x 1^2) :
      |v| ≤ 0.867 ∧ |z| ≤ 0.867 := by
    have u : x 1^2 ≤ 0.867^2 := by nlinarith [b.1,b.2]
    constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;> nlinarith
  have l1 := abs_le.mp (w _ _ l).1
  have l2 := abs_le.mp (w _ _ l).2
  have m1 := abs_le.mp (w _ _ m).1
  have m2 := abs_le.mp (w _ _ m).2
  intro i
  have u := abs_lt.mp (error d i)
  suffices z : ((outer.lo i:ℤ):ℝ)-1 < q i ∧ (q i:ℝ) < ((outer.hi i:ℤ):ℝ)+1 by
    have z' : outer.lo i - 1 < q i ∧ q i < outer.hi i + 1 := by exact_mod_cast z
    omega
  fin_cases i <;> norm_num [outer] at u ⊢ <;> constructor <;> linarith

theorem ordered {x : Cells.E} {q : Node} (h : Zone.Reduced x) (d : close x q) : order q := by
  obtain ⟨_,_,ph,_,_,_,e,f,g⟩ := h
  let t := (1000000000000:ℝ)
  have jump (i) : |(q i:ℝ)| ≤ t*|x i|+0.87 := by
    have j := abs_add_le ((q i:ℝ)-t*x i) (t*x i)
    rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : 0 < t)] at j
    unfold t at *
    linarith only [j,error d i]
  have pos : 0 < t := by norm_num
  have m (i j : Fin 8) (b : (x i)^2+(x j)^2 ≤ (x 1)^2) :
      q i^2+q j^2 ≤ (q 1+3)^2 := by
    have b₁ : |x i| ≤ x 1 := by
      apply le_of_sq_le_sq _ (by linarith only [ph.1]);rw [sq_abs];linarith [sq_nonneg (x j)]
    have b₂ : |x j| ≤ x 1 := by
      apply le_of_sq_le_sq _ (by linarith only [ph.1]);rw [sq_abs];linarith [sq_nonneg (x i)]
    have ctrl (k) (w : |x k| ≤ x 1) :
        (q k:ℝ)^2 ≤ t^2*(x k)^2+1.74*(t*x 1)+0.87^2 := by
      have u := pow_le_pow_left₀ (abs_nonneg _) (jump k) 2
      rw [sq_abs] at u
      have z := congrArg (fun a => t^2*a) (sq_abs (x k))
      linarith only [z,u,mul_le_mul_of_nonneg_left w pos.le]
    have a : t*x 1 + 2 ≤ (q 1:ℝ)+3 := by
      unfold t;linarith only [(abs_lt.mp (error d 1)).1]
    have nu : 0 ≤ t*x 1 := mul_nonneg pos.le (by linarith only [ph.1])
    have v := pow_le_pow_left₀ (by linarith only [nu]) a 2
    have comp : (q i:ℝ)^2+(q j:ℝ)^2 ≤ ((q 1:ℝ)+3)^2 := by
      linarith only [ctrl i b₁,ctrl j b₂,mul_le_mul_of_nonneg_left b (sq_nonneg t),v,nu]
    exact_mod_cast comp
  refine ⟨?_,m 3 4 f,m 6 7 g⟩
  have a := mul_le_mul_of_nonneg_left e pos.le
  have u := jump 7
  unfold t at a u
  have v : |(q 7:ℝ)| ≤ (q 4:ℝ)+2 := by linarith only [u,a,(abs_lt.mp (error d 4)).1]
  exact_mod_cast v

theorem price : Origin.scale+13000*(1/(N:ℝ)) < (R:ℝ) := by
  norm_num [N,R];linarith only [Origin.scale_interval.2]

def Core (x : Cells.E) := Zone.Reduced x ∧
  Metric.closedBall (centroid (geom x)) (1/7000) ⊆ hull (geom x)

theorem discard {x : Cells.E} {q : Node} (k : Core x) (d : close x q)
    (v : Witness (geom (grid N q)) (R:ℝ)) : Origin.scale < number (hull (geom x)) := by
  have p : 0 < 1/(N:ℝ) := by norm_num [N]
  have u : 1/(N:ℝ) ≤ 1/8700000 := by norm_num [N]
  have hi : 0 < Origin.scale+13000*(1/(N:ℝ)) := by linarith only [p,Origin.scale_interval.1]
  have vp : 0 < 6090*(1/(N:ℝ)) := by positivity
  have lt : 6090*(1/(N:ℝ)) < 1 := by linarith only [u]
  have f := Box7.genuine k.1.1
  unfold close at d
  obtain ⟨l,_⟩ := Bracket.persist vp lt (Metric.ball_subset_closedBall.trans k.2)
    (Q:=geom (grid N q)) (by linarith only [d])
  have fq := Bracket.inflate (sub_pos.mpr lt) f l
  have rgt := lower fq (hi.trans price) v
  exact from_remote f k.2 p u d (Uniform.passes_below fq hi (price.trans_le rgt))
#print axioms reduced
#print axioms ordered
#print axioms discard
end
end Five.Atlas
