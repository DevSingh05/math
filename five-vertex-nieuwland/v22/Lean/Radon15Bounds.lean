import Radon15Chart
/-! Bounds on the normal coordinates of any exception.
A direction orthogonal to the unit edge and to the pole line
measures a width no larger than the equatorial altitude. -/
noncomputable section
namespace Five.Radon15
open Tetra FourVertex Meter Chord15 Oblique14 Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
variable {a h x y u p q v : ℝ}

lemma widths (m : Cross a h x y u p q v)
    (low : number (hull (family a h x y u p q v)) < 1.0073) :
    0.0086 * max 1 (chord x y u p q v) < min h (u+v) := by
  let Q := family a h x y u p q v
  have d : dist (Q 4) (Q 3)=chord x y u p q v := length_eq _ _ _ _ _ _ _ _
  have pd := chord_pos m
  have edge : dist (Q 1) (Q 0)=1 := oa
  have sound : Strip15.Sound Q := Strip15.lower_width (Oblique14.full m.ph m.pu) low
  have gen (n : Space) (un : ⟪n,n⟫=1) (w : ℝ)
      (bound : ∀ i j, ⟪n,Q i⟫-⟪n,Q j⟫ ≤ w) :
      0.0086*max 1 (chord x y u p q v)<w := by
    obtain ⟨i,j,k⟩ := sound 1 0 n un
    obtain ⟨r,s,t⟩ := sound 4 3 n un
    rw [edge] at k
    rw [d] at t
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.0086),max_lt_iff]
    exact ⟨k.trans_le (bound i j),t.trans_le (bound r s)⟩
  apply lt_min
  · obtain ⟨n,k,ax⟩ := axis (show 0<dist (Q 4) (Q 3) by rw [d];exact pd)
    obtain ⟨r,s,z,f⟩ := Broad13.turn n k
    apply gen _ f.1
    apply lift_span m.meet ax f.2.2
    have t : |r|≤1 := by rw [abs_le];constructor <;> nlinarith only [z,sq_nonneg s]
    have w := (abs_le.mp t)
    have le := mul_le_mul_of_nonneg_right w.2 m.ph.le
    have ge := mul_le_mul_of_nonneg_right w.1 m.ph.le
    intro i hi j hj
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [family,Shadow9.dot] <;> linarith only [le,ge,m.ph]
  let n : Space := !₂[0,0,1]
  have e (i : Vertex) : -u ≤ ⟪n,Q i⟫ ∧ ⟪n,Q i⟫ ≤ v := by
    fin_cases i <;> norm_num [n,Q,family,Shadow9.dot] <;>
      constructor! <;> linarith only [m.pu,m.pv]
  apply gen n (by rw [Shadow9.dot];norm_num [n])
  intro i j;linarith only [e i,e j]

lemma convex_coordinate (m : Cross a h x y u p q v) (n : Space) (w : ℝ)
    (g : ∀ i ∈ base, 0≤⟪n,family a h x y u p q v i⟫ ∧ ⟪n,family a h x y u p q v i⟫≤w) :
    0 ≤ v*⟪n,family a h x y u p q v 3⟫+u*⟪n,family a h x y u p q v 4⟫ ∧
    v*⟪n,family a h x y u p q v 3⟫+u*⟪n,family a h x y u p q v 4⟫ ≤ (u+v)*w := by
  let Q := family a h x y u p q v
  obtain ⟨t,s⟩ := m.meet
  let X := Q 3+t • (Q 4-Q 3)
  have mem : X ∈ convexHull ℝ (Q '' (↑base : Set Vertex)) := s
  have get (U : Space) (b : ℝ)
      (k : ∀ i ∈ base, ⟪U,Q i⟫≤b) : ⟪U,X⟫≤b := by
    have cv : Convex ℝ {z : Space | ⟪U,z⟫ ≤ b} := by
      intro x hx y hy l r hl hr q
      change ⟪U,x⟫≤b at hx
      change ⟪U,y⟫≤b at hy
      change ⟪U,l • x+r • y⟫ ≤ b
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      linarith only [mul_le_mul_of_nonneg_left hx hl,mul_le_mul_of_nonneg_left hy hr,
        congrArg (fun z => z*b) q]
    exact convexHull_min (by rintro _ ⟨j,hj,rfl⟩;exact k j hj) cv mem
  have z (d : ℝ) : ⟪(!₂[0,0,d] : Space),X⟫≤0 := by
    apply get
    intro i hi
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [Shadow9.dot,Q,family]
  have t1 := z 1
  have t2 := z (-1)
  simp [X,Q,family,Shadow9.dot] at t1 t2
  have t3 : (u+v)*t=u := by linarith only [t1,t2]
  have lo := get (-n) 0 (by intro i k;rw [inner_neg_left];exact neg_nonpos.mpr (g i k).1)
  have hi := get n w (fun i k => (g i k).2)
  rw [inner_neg_left] at lo
  have eq : (u+v)*⟪n,X⟫ = v*⟪n,Q 3⟫+u*⟪n,Q 4⟫ := by
    unfold X
    rw [inner_add_right,real_inner_smul_right,inner_sub_right,mul_add,←mul_assoc,t3]
    ring
  change 0≤v*⟪n,Q 3⟫+u*⟪n,Q 4⟫ ∧ v*⟪n,Q 3⟫+u*⟪n,Q 4⟫≤_
  rw [←eq]
  have t4 := (add_pos m.pu m.pv).le
  exact ⟨mul_nonneg t4 (neg_nonpos.mp lo),mul_le_mul_of_nonneg_left hi t4⟩

lemma band {U V a b c d : ℝ} (pu : 0<U) (pv : 0<V) (pd : 0<d)
    (m : 0≤V*a+U*b ∧ V*a+U*b≤(U+V)*c) (z : (a-b)^2≤d^2) :
    (-d≤a ∧ a≤c+d) ∧ (-d≤b ∧ b≤c+d) := by
  have t := abs_le.mp (show |a-b|≤d by apply le_of_sq_le_sq _ pd.le;rw [sq_abs];exact z)
  have f := mul_le_mul_of_nonneg_left t.1 pu.le
  have g := mul_le_mul_of_nonneg_left t.2 pu.le
  have k := mul_le_mul_of_nonneg_left t.1 pv.le
  have j := mul_le_mul_of_nonneg_left t.2 pv.le
  split_ands <;> apply le_of_mul_le_mul_left _ (add_pos pu pv) <;> linarith only [f,g,k,j,m.1,m.2]

def box (x y u p q v h D : ℝ) : Prop :=
    ((-D≤x ∧ x≤1+D) ∧ (-D≤p ∧ p≤1+D)) ∧
    ((-D≤y ∧ y≤h+D) ∧ (-D≤q ∧ q≤h+D)) ∧ u+v≤D

theorem coordinates (m : Cross a h x y u p q v) : box x y u p q v h (chord x y u p q v) := by
  let Q := family a h x y u p q v
  have l : ∀ i ∈ base, 0≤⟪F,Q i⟫ ∧ ⟪F,Q i⟫≤1 := by
    intro i hi
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Shadow9.dot]
    rcases hi with rfl|rfl|rfl <;> norm_num [F,Q,family];exact m.pos
  have t : ∀ i ∈ base, 0≤⟪Y,Q i⟫ ∧ ⟪Y,Q i⟫≤h := by
    intro i hi
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> norm_num [Y,Q,family,Shadow9.dot] <;> exact m.ph.le
  have left := convex_coordinate m F 1 l
  have right := convex_coordinate m Y h t
  simp [Shadow9.dot,F,Y,family,-mul_one] at left right
  have pd := chord_pos m
  have e : chord x y u p q v ^ 2=(p-x)^2+(q-y)^2+(u+v)^2 := sq_sqrt (by positivity)
  refine ⟨band m.pu m.pv pd left ?_,band m.pu m.pv pd right ?_,le_of_sq_le_sq ?_ pd.le⟩
  all_goals linarith only [e,sq_nonneg (p-x),sq_nonneg (q-y),sq_nonneg (u+v)]
#print axioms coordinates
#print axioms widths
end Five.Radon15
