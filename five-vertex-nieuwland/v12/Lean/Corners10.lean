import MovingSpin

/-! A box with an adaptive end-on fit and a pair of endpoints for
which no common unit spin can work in the same host triangle. -/
namespace Five.Corners10
open Box7 Box7.Pack Cells Atlas Spin8
set_option maxRecDepth 20000
set_option maxHeartbeats 2700000

def block : Box :=
  ⟨![73021098943,156332158811,9955382691,1,140753883573,0,-79028137472,1],
   ![103519591875,158056274943,990044617309,35951809095,144140885794,1000000000000,0,72070442898]⟩
def law : Rotor.Law := ⟨7,⟨99,-20,101,1⟩,10000,2020,-5357⟩

def sample (upper : Bool) : Node :=
  if upper then ![73021098943,158056274943,500000000000,35951809095,144140885794,500000000000,-79028137472,72070442898]
  else ![73021098943,158056274943,500000000000,1,144140885794,500000000000,-79028137472,1]

theorem inside : ∀ u, InBox (sample u) block := by unfold InBox; decide +kernel

theorem certified : Rotor.ok block law := by decide +kernel

theorem all_fit {z : Node} (hz : InBox z block) :
    Witness (geom (grid N z)) (R:ℝ) := Rotor.fit hz certified

theorem strict {z : Node} {x : Cells.E} (hz : InBox z block)
    (h : Atlas.Core x) (d : Atlas.close x z) :
    Origin.scale < FourVertex.number (hull (geom x)) :=
  Rotor.safe_cell hz certified h d

theorem distinct : law.first.p*law.last.q ≠ law.last.p*law.first.q := by decide +kernel

/-- A fixed spin lets translations vary independently from point to point. -/
def Fits (z : Node) (p q e s : ℝ) : Prop :=
  EndView.clears (grid N z 0) (grid N z 1) s
    (EndView.turnX (grid N z) p q) (EndView.turnY (grid N z) p q e)

abbrev Ray := ℤ × ℤ
def dot (x y : Ray) : ℤ := x.1*y.1+x.2*y.2
def det (x y : Ray) : ℤ := x.1*y.2-x.2*y.1

def normal (z : Node) (e : ℤ) (i j k : Vertex) : Ray :=
  (10064*(z 1*(y z j-y z i)+e*(z 0*t z i+(1000000000000-z 0)*t z j-1000000000000*t z k)),
   10064*(z 1*(t z j-t z i)-e*(z 0*y z i+(1000000000000-z 0)*y z j-1000000000000*y z k)))
def limit (z : Node) : ℤ := 10000000000000000 * z 1

private lemma from_fit {z : Node} {e : ℤ} {p q s : ℝ} (h : Fits z p q e s)
    (hs : 1.0064 ≤ s) (ph : 0 < z 1)
    (i j k : Vertex) :
    (normal z e i j k).1*p + (normal z e i j k).2*q ≤ (limit z:ℝ) := by
  have g : 1.0064 * EndView.fee (grid N z 0) (grid N z 1)
      (EndView.turnX (grid N z) p q) (EndView.turnY (grid N z) p q e) i j k ≤ grid N z 1 := by
    have hh : 0 < grid N z 1 := div_pos (by exact_mod_cast ph) (by norm_num [N])
    have a := h i j k
    rcases le_total 0 (EndView.fee (grid N z 0) (grid N z 1)
      (EndView.turnX (grid N z) p q) (EndView.turnY (grid N z) p q e) i j k) with t|t
    · exact (mul_le_mul_of_nonneg_right hs t).trans a
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) t).trans hh.le
  have yz (a : Vertex) : ix (grid N z) 1 a = (y z a:ℝ)/1000000000000 ∧
      ix (grid N z) 2 a = (t z a:ℝ)/1000000000000 := by
    fin_cases a <;> norm_num [y,t,ix,grid,data,N]
  simp only [EndView.fee,EndView.turnX,EndView.turnY,(yz i).1,(yz i).2,
    (yz j).1,(yz j).2,(yz k).1,(yz k).2] at g
  norm_num [grid,N] at g
  norm_num [normal,limit]
  linarith only [g]

/-- The quadratic gap is positive on the entire angular cone if its two
diagonal coefficients are positive and the mixed one is nonnegative. -/
def Strong (u v n : Ray) (L : ℤ) : Prop :=
  0 < det u v ∧ 0 < dot n u ∧ 0 < dot n v ∧
  L^2*dot u u < (dot n u)^2 ∧ L^2*dot v v < (dot n v)^2 ∧
  L^2*dot u v ≤ dot n u * dot n v
instance (u v n : Ray) (L : ℤ) : Decidable (Strong u v n L) := by
  unfold Strong;infer_instance

def before (u : Ray) (p q : ℝ) := (u.1:ℝ)*q - (u.2:ℝ)*p

private lemma strong_sound {u v n : Ray} {L : ℤ} (h : Strong u v n L)
    {p q : ℝ} (unit : p^2+q^2=1) (left : 0 ≤ before u p q) (right : before v p q ≤ 0) :
    (L:ℝ) < n.1*p + n.2*q := by
  obtain ⟨pos,c,d,aa,bb,ab⟩ := h
  have pos' := (Int.cast_lt (R:=ℝ)).mpr pos
  have c' := (Int.cast_lt (R:=ℝ)).mpr c
  have d' := (Int.cast_lt (R:=ℝ)).mpr d
  have aa' := (Int.cast_lt (R:=ℝ)).mpr aa
  have bb' := (Int.cast_lt (R:=ℝ)).mpr bb
  have ab' := (Int.cast_le (R:=ℝ)).mpr ab
  push_cast at pos' c' d' aa' bb' ab'
  let a := -before v p q
  let b := before u p q
  have an : 0 ≤ a := neg_nonneg.mpr right
  have bn : 0 ≤ b := left
  have x : a*(u.1:ℝ)+b*v.1 = (det u v:ℝ)*p := by
    simp only [a,b,before,det]; push_cast;ring
  have y : a*(u.2:ℝ)+b*v.2 = (det u v:ℝ)*q := by
    simp only [a,b,before,det]; push_cast;ring
  have size : a^2*(dot u u:ℝ)+b^2*(dot v v:ℝ)+2*a*b*(dot u v:ℝ) = (det u v:ℝ)^2 := by
    calc
      _ = (a*(u.1:ℝ)+b*v.1)^2+(a*(u.2:ℝ)+b*v.2)^2 := by
        simp only [dot];push_cast;ring
      _ = _ := by rw [x,y,mul_pow,mul_pow,←mul_add,unit,mul_one]
  have mix := mul_le_mul_of_nonneg_left ab' (mul_nonneg an bn)
  have g : (L:ℝ)^2*(det u v:ℝ)^2 < (a*(dot n u:ℝ)+b*(dot n v:ℝ))^2 := by
    have e := congrArg (fun t : ℝ => (L:ℝ)^2*t) size
    rcases an.eq_or_lt with l|l
    · have bp : 0 < b := by
        by_contra! f
        have z := le_antisymm f bn
        have w := sq_pos_of_pos pos'
        rw [←size,←l,z] at w
        norm_num at w
      linarith only [mul_lt_mul_of_pos_left bb' (sq_pos_of_pos bp),
        mul_le_mul_of_nonneg_left aa'.le (sq_nonneg a),mix,e]
    · linarith only [mul_lt_mul_of_pos_left aa' (sq_pos_of_pos l),
        mul_le_mul_of_nonneg_left bb'.le (sq_nonneg b),mix,e]
  have e : a*(dot n u:ℝ)+b*(dot n v:ℝ) = (det u v:ℝ)*(n.1*p+n.2*q) := by
    simp only [dot];push_cast
    linear_combination (n.1:ℝ)*x+(n.2:ℝ)*y
  have h' : (L:ℝ)*(det u v:ℝ) < a*(dot n u:ℝ)+b*(dot n v:ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (add_nonneg (mul_nonneg an c'.le) (mul_nonneg bn d'.le))
      (by rwa [mul_pow])
  rw [e,mul_comm (L:ℝ)] at h'
  exact lt_of_mul_lt_mul_left h' pos'.le

structure Step where
  ray : Ray
  which : Bool
  i : Vertex
  j : Vertex
  k : Vertex

def wideEnough (e : Bool → ℤ) (u : Ray) (s : Step) : Prop :=
  Strong u s.ray (normal (sample s.which) (e s.which) s.i s.j s.k)
    (limit (sample s.which))
instance (e u s) : Decidable (wideEnough e u s) := by unfold wideEnough;infer_instance

def covers (e : Bool → ℤ) (z : Ray) : Ray → List Step → Bool
  | u, [] => decide (u=z)
  | u, a::L => decide (wideEnough e u a) && covers e z a.ray L

theorem positive : ∀ x, 0 < sample x 1 := by decide +kernel

private theorem follow {e : Bool → ℤ} {p q : ℝ} {s : Bool → ℝ} {u z : Ray}
    (unit : p^2+q^2=1) (scale : ∀ b, 1.0064 ≤ s b)
    (fit : ∀ b, Fits (sample b) p q (e b) (s b))
    {L : List Step} (ok : covers e z u L = true) (a : 0 ≤ before u p q)
    (b : 0 < before u p q ∨ L ≠ []) : 0 < before z p q := by
  induction L generalizing u with
  | nil =>
    rw [covers,decide_eq_true_eq] at ok
    rw [← ok]; exact b.resolve_right (by simp)
  | cons t L ih =>
    rw [covers,Bool.and_eq_true,decide_eq_true_eq] at ok
    have jump : 0 < before t.ray p q := by
      by_contra! w
      exact (strong_sound ok.1 unit a w).not_ge
        (from_fit (fit t.which) (scale t.which) (positive t.which) t.i t.j t.k)
    exact ih ok.2 jump.le (Or.inl jump)

def signs (l r : ℤ) : Bool → ℤ := fun x => if x then r else l
def checked (l r : ℤ) (top bottom : List Step) :=
  covers (signs l r) (-1,0) (1,0) top && covers (signs l r) (1,0) (-1,0) bottom &&
  decide (0 < top.length ∧ 0 < bottom.length)
def arcsPPTop : List Step := [
  ⟨(1, 1), true, 4, 3, 2⟩,
  ⟨(0, 1), false, 0, 3, 2⟩,
  ⟨(-1, 1), false, 0, 4, 2⟩,
  ⟨(-1, 0), false, 2, 4, 3⟩]

def arcsPPBottom : List Step := [
  ⟨(-3, -1), false, 2, 0, 3⟩,
  ⟨(-2, -1), false, 0, 2, 3⟩,
  ⟨(-1, -1), false, 0, 2, 3⟩,
  ⟨(0, -1), false, 2, 2, 3⟩,
  ⟨(1, -1), false, 0, 2, 4⟩,
  ⟨(2, -1), false, 3, 3, 4⟩,
  ⟨(3, -1), false, 3, 3, 4⟩,
  ⟨(4, -1), false, 3, 3, 4⟩,
  ⟨(9, -2), false, 3, 3, 4⟩,
  ⟨(14, -3), false, 3, 3, 4⟩,
  ⟨(19, -4), false, 3, 3, 4⟩,
  ⟨(24, -5), false, 3, 3, 4⟩,
  ⟨(29, -6), false, 3, 3, 4⟩,
  ⟨(5, -1), true, 4, 3, 0⟩,
  ⟨(1, 0), true, 4, 3, 0⟩]

def arcsPMTop : List Step := [
  ⟨(1, 1), true, 0, 2, 3⟩,
  ⟨(0, 1), false, 0, 3, 2⟩,
  ⟨(-1, 1), false, 0, 4, 2⟩,
  ⟨(-1, 0), false, 2, 4, 3⟩]

def arcsPMBottom : List Step := [
  ⟨(-3, -1), false, 2, 0, 3⟩,
  ⟨(-2, -1), false, 0, 2, 3⟩,
  ⟨(-1, -1), false, 0, 2, 3⟩,
  ⟨(0, -1), false, 2, 2, 3⟩,
  ⟨(1, -1), false, 0, 2, 4⟩,
  ⟨(2, -1), false, 3, 3, 4⟩,
  ⟨(3, -1), false, 3, 3, 4⟩,
  ⟨(4, -1), false, 3, 3, 4⟩,
  ⟨(5, -1), true, 4, 0, 3⟩,
  ⟨(6, -1), true, 4, 0, 3⟩,
  ⟨(1, 0), true, 4, 2, 3⟩]

def arcsMPTop : List Step := [
  ⟨(1, 1), false, 0, 2, 3⟩,
  ⟨(0, 1), false, 0, 2, 4⟩,
  ⟨(-1, 1), false, 2, 2, 4⟩,
  ⟨(-1, 0), false, 2, 3, 4⟩]

def arcsMPBottom : List Step := [
  ⟨(-1, -1), false, 2, 3, 2⟩,
  ⟨(0, -1), false, 0, 4, 2⟩,
  ⟨(1, -1), false, 3, 4, 2⟩,
  ⟨(2, -1), false, 4, 4, 3⟩,
  ⟨(3, -1), false, 4, 4, 3⟩,
  ⟨(4, -1), false, 4, 4, 3⟩,
  ⟨(9, -2), false, 4, 4, 3⟩,
  ⟨(14, -3), false, 4, 4, 3⟩,
  ⟨(19, -4), false, 4, 4, 3⟩,
  ⟨(24, -5), false, 4, 4, 3⟩,
  ⟨(29, -6), false, 4, 4, 3⟩,
  ⟨(5, -1), true, 4, 3, 0⟩,
  ⟨(1, 0), true, 4, 3, 0⟩]

def arcsMMTop : List Step := [
  ⟨(1, 1), false, 0, 2, 3⟩,
  ⟨(0, 1), false, 0, 2, 4⟩,
  ⟨(-1, 1), false, 2, 2, 4⟩,
  ⟨(-1, 0), false, 2, 3, 4⟩]

def arcsMMBottom : List Step := [
  ⟨(-1, -1), false, 2, 3, 2⟩,
  ⟨(0, -1), false, 0, 4, 2⟩,
  ⟨(1, -1), false, 3, 4, 2⟩,
  ⟨(2, -1), false, 4, 4, 3⟩,
  ⟨(3, -1), false, 4, 4, 3⟩,
  ⟨(4, -1), false, 4, 4, 3⟩,
  ⟨(5, -1), true, 4, 0, 3⟩,
  ⟨(6, -1), true, 4, 0, 3⟩,
  ⟨(1, 0), true, 4, 2, 3⟩]

theorem passPP : checked 1 1 arcsPPTop arcsPPBottom = true := by decide +kernel
theorem passPM : checked 1 (-1) arcsPMTop arcsPMBottom = true := by decide +kernel
theorem passMP : checked (-1) 1 arcsMPTop arcsMPBottom = true := by decide +kernel
theorem passMM : checked (-1) (-1) arcsMMTop arcsMMBottom = true := by decide +kernel

private theorem excluded {l r : ℤ} {top bottom : List Step}
    (cert : checked l r top bottom = true) {p q : ℝ}
    (unit : p^2+q^2 = 1) {s : Bool → ℝ} (scale : ∀ b, 1.0064 ≤ s b)
    (f : ∀ b, Fits (sample b) p q (signs l r b) (s b)) : False := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨a,b⟩,c,d⟩ := cert
  rcases le_total 0 q with h|h
  · have w := follow unit scale f a (by simpa [before] using h)
      (Or.inr (by rintro rfl; simp at c))
    norm_num [before] at w
    linarith
  · have w := follow unit scale f b (by simpa [before] using h)
      (Or.inr (by rintro rfl; simp at d))
    norm_num [before] at w
    linarith

/-- Even the choice of handedness can be made for each endpoint separately.
Only the unit direction of the first planar axis is shared. -/
theorem separate {p q : ℝ} (unit : p^2+q^2=1) {e s : Bool → ℝ}
    (he : ∀ b, e b ^ 2 = 1) (hs : ∀ b, 1.0064 ≤ s b) :
    ¬ ∀ b, Fits (sample b) p q (e b) (s b) := by
  intro f
  have z (b) : e b = 1 ∨ e b = -1 := by
    have t : (e b - 1)*(e b + 1) = 0 := by nlinarith only [he b]
    rcases mul_eq_zero.mp t with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases z false with a|a <;> rcases z true with b|b
  · apply excluded passPP unit hs
    intro i; have h := f i; cases i <;> simp only [a,b] at h <;> simpa [signs] using h
  · apply excluded passPM unit hs
    intro i; have h := f i; cases i <;> simp only [a,b] at h <;> simpa [signs] using h
  · apply excluded passMP unit hs
    intro i; have h := f i; cases i <;> simp only [a,b] at h <;> simpa [signs] using h
  · apply excluded passMM unit hs
    intro i; have h := f i; cases i <;> simp only [a,b] at h <;> simpa [signs] using h

/-- Every translated and enlarged projected vertex lies in the triangle
with vertices (0,0), (1,0), (a,h), allowing boundary contact. -/
def TriangleFit (z : Node) (p q e s : ℝ) : Prop :=
  let a := grid N z 0
  let h := grid N z 1
  let X := EndView.turnX (grid N z) p q
  let Y := EndView.turnY (grid N z) p q e
  ∃ T U : ℝ, ∀ i, 0 ≤ s*Y i+U ∧ a*(s*Y i+U) ≤ h*(s*X i+T) ∧
    h*(s*X i+T)+(1-a)*(s*Y i+U) ≤ h

theorem no_common {p q : ℝ} (unit : p^2+q^2=1) :
    ¬ ∀ b, ∃ e s : ℝ, e^2=1 ∧ 1.0064 ≤ s ∧ TriangleFit (sample b) p q e s := by
  intro f
  choose e s h using f
  apply separate unit (e:=e) (s:=s) (fun b => (h b).1) (fun b => (h b).2.1)
  intro b
  have pos : 0 < grid N (sample b) 1 :=
    div_pos (by exact_mod_cast positive b) (by norm_num [N])
  exact (EndView.shift pos).mpr (h b).2.2

#print axioms all_fit
#print axioms strict
#print axioms separate
#print axioms no_common
end Five.Corners10
