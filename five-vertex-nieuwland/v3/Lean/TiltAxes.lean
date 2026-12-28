import FiveBase

/-! A discrete choice of transverse coordinates near any prescribed pair.
There are 51 offsets, with at most one excluded by each ordered pair
and each choice of a small component. -/
noncomputable section
namespace Five.Tilt
set_option maxHeartbeats 1500000
namespace Axes

def trial (q m : ℝ) (i : Fin 51) := q + m*i.val/1000

theorem near {q m : ℝ} (p : 0 < m) (i : Fin 51) :
    |trial q m i-q| ≤ m/20 := by
  have e : (i.val:ℝ) ≤ 50 := by exact_mod_cast (show i.val ≤ 50 by omega)
  rw [trial,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e p.le]

theorem gap {q m : ℝ} (p : 0 < m) (i j : Fin 51) (ne : i ≠ j) :
    m/1000 ≤ |trial q m i-trial q m j| := by
  unfold trial
  rcases lt_or_gt_of_ne ne with lt|lt
  · have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left e p.le]) (neg_le_abs _)
  · have e : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from lt)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left e p.le]) (le_abs_self _)

def bad (a b m X Y : ℝ) : Prop :=
   |a*X-b*Y| < (m/(50000 * |a|)) * |a*Y+b*X|

lemma estimate {a b m X Y : ℝ} (p : 0 < m) (s : m ≤ 20 * |a|)
    (pa : 0 < |a|) (rel : |b| ≤ 2 * |a|)
    (h : bad a b m X Y) :
    |a*X-b*Y| < m/3000 * |Y| := by
  have main : |a| * |X| ≤ |a*X-b*Y|+2 * |a| * |Y| := by
    have g := abs_add_le (a*X-b*Y) (b*Y)
    rw [sub_add_cancel,abs_mul a X,abs_mul b Y] at g
    exact g.trans (add_le_add_right (mul_le_mul_of_nonneg_right rel (abs_nonneg _)) _)
  have alt : |a*Y+b*X| ≤ |a| * |Y|+2 * |a| * |X| := by
    have g := abs_add_le (a*Y) (b*X)
    rw [abs_mul,abs_mul] at g
    exact g.trans (add_le_add_right (mul_le_mul_of_nonneg_right rel (abs_nonneg _)) _)
  unfold bad at h
  have small : |a| * |X| < 3 * |a| * |Y| := by
    have r := mul_le_mul_of_nonneg_right
      (show m/(50000* |a|) ≤ 1/10 by rw [div_le_iff₀ (by positivity : 0 < 50000* |a|)];linarith only [s,pa]) (abs_nonneg (a*Y+b*X))
    linarith only [main,h,alt,r,mul_nonneg pa.le (abs_nonneg Y)]
  have k : |a*Y+b*X| ≤ 7 * |a| * |Y| := by
    linarith only [alt,small]
  apply h.trans_le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left k p.le,
    mul_nonneg (mul_nonneg p.le pa.le) (abs_nonneg Y)]

lemma exclusive {a q m X Y : ℝ} (p : 0 < m) (s : m ≤ 20 * |a|)
    (pa : 0 < |a|)
    (rel : ∀ k, |trial q m k| ≤ 2 * |a|) {i j : Fin 51}
    (h : bad a (trial q m i) m X Y) (k : bad a (trial q m j) m X Y) : i=j := by
  by_contra e
  have hi := estimate p s pa (rel i) h
  have hj := estimate p s pa (rel j) k
  have t := abs_sub (a*X-trial q m j*Y) (a*X-trial q m i*Y)
  rw [show a*X-trial q m j*Y-(a*X-trial q m i*Y) =
    (trial q m i-trial q m j)*Y by ring, abs_mul] at t
  linarith only [hi,hj,t,mul_le_mul_of_nonneg_right (gap (q:=q) p i j e) (abs_nonneg Y),
    mul_nonneg p.le (abs_nonneg Y)]

def good (m a b X Y : ℝ) : Prop :=
  (m/(50000 * |a|)) * |a*Y-b*X| ≤ |a*X+b*Y| ∧ (m/(50000 * |a|)) * |a*X+b*Y| ≤ |a*Y-b*X|

theorem choose {p q m : ℝ} (pm : 0 < m) (pq : |q| ≤ |p|)
    (x y : Vertex → Vertex → ℝ) :
    ∃ a b : ℝ, |a-p| ≤ m/16 ∧ |b-q| ≤ m/16 ∧ |a| = |p|+m/20 ∧ |b| ≤ |a| ∧
      ∀ i j, good m a b (x i j) (y i j) := by
  obtain ⟨a,e,f⟩ : ∃ a : ℝ, |a-p| ≤ m/16 ∧ |a| = |p|+m/20 := by
    rcases le_total p 0 with r|r
    · refine ⟨p-m/20,?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonpos r,abs_of_nonpos (by linarith : p-m/20 ≤ 0)];ring
    · refine ⟨p+m/20,?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonneg r,abs_of_nonneg (by linarith : 0 ≤ p+m/20)]
  have ap : 0 < |a| := by linarith [abs_nonneg p]
  have au : m ≤ 20* |a| := by linarith [abs_nonneg p]
  have h (k) : |trial q m k| ≤ |a| := by
    have t := abs_add_le (trial q m k-q) q
    rw [sub_add_cancel] at t
    linarith only [t,pq,f,near (q:=q) pm k]
  have hit : ∃ k, ∀ i j, good m a (trial q m k) (x i j) (y i j) := by
    by_contra! neg
    let issue (k : Fin 51) (c : Vertex × Vertex × Bool) :=
      let u := x c.1 c.2.1
      let v := y c.1 c.2.1
      bad a (trial q m k) m (if c.2.2 then u else v) (if c.2.2 then -v else u)
    have witness (k : Fin 51) : ∃ c, issue k c := by
      obtain ⟨i,j,u⟩ := neg k
      unfold good at u
      rcases not_and_or.mp u with l|r
      · refine ⟨(i,j,true),?_⟩
        change bad a (trial q m k) m (x i j) (-y i j)
        rw [bad,mul_neg,sub_neg_eq_add,mul_neg,neg_add_eq_sub,
          abs_sub_comm]
        exact lt_of_not_ge l
      · exact ⟨(i,j,false),lt_of_not_ge r⟩
    choose idx hi using witness
    have inj : Function.Injective idx := by
      intro i j ij
      have g := hi i
      rw [ij] at g
      exact exclusive pm au ap (fun k => by linarith only [h k,ap]) g (hi j)
    have nn := Fintype.card_le_of_injective idx inj
    norm_num [Vertex] at nn
  obtain ⟨k,g⟩ := hit
  exact ⟨a,trial q m k,e,by linarith [near (q:=q) pm k],f,h k,g⟩

lemma rate {m p q a b y x : ℝ} (pm : 0 < m) (sm : m ≤ 1)
    (pa : |a| = |p| + (1+|p|+|q|)*m/20) (pb : |b| ≤ |a|)
    (h : (1+|p|+|q|)*m/(50000 * |a|) * |x| ≤ |y|) :
    (m/10^5)^2 * (1+a^2+b^2) * x^2 ≤ (a^2+b^2)*y^2 := by
  let L := 1+|p|+|q|
  have l : 1 ≤ L := by unfold L;linarith [abs_nonneg p,abs_nonneg q]
  have z : 0 < L := by linarith
  have ap : 0 < |a| := by linarith only [pa,abs_nonneg p,mul_pos z pm]
  have upper : |a| ≤ (11:ℝ)/10*L := by
    change |a| = |p|+L*m/20 at pa
    have u : |p| ≤ L := by unfold L;linarith [abs_nonneg q]
    linarith only [pa,u,z,mul_le_mul_of_nonneg_left sm z.le]
  have q1 := sq_le_sq.mpr (upper.trans (le_abs_self _))
  have q2 := sq_le_sq.mpr pb
  have q3 : 1+a^2+b^2 ≤ 4*L^2 := by
    nlinarith only [q1,q2,l]
  change L*m/(50000 * |a|) * |x| ≤ |y| at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  have g := pow_le_pow_left₀ (show 0 ≤ L*m * |x| by positivity) h 2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at g
  have step := mul_le_mul_of_nonneg_left q3
    (show 0 ≤ m^2*x^2 by positivity)
  linarith only [g,step,mul_nonneg (sq_nonneg b) (sq_nonneg y)]

def squared (m a b X Y : ℝ) : Prop :=
  (m/10^5)^2*(1+a^2+b^2)*(a*Y-b*X)^2 ≤ (a^2+b^2)*(a*X+b*Y)^2 ∧
  (m/10^5)^2*(1+a^2+b^2)*(a*X+b*Y)^2 ≤ (a^2+b^2)*(a*Y-b*X)^2

lemma ordered {p q m : ℝ} (pm : 0<m) (sm : m ≤ 1) (ord : |q| ≤ |p|)
    (x y : Vertex → Vertex → ℝ) :
    ∃ a b : ℝ, |a-p| ≤ (1+|p|+|q|)*m/16 ∧ |b-q| ≤ (1+|p|+|q|)*m/16 ∧
      (m/100)^2 ≤ a^2+b^2 ∧ ∀ i j, squared m a b (x i j) (y i j) := by
  obtain ⟨a,b,u,v,t,l,h⟩ := choose (m:=(1+|p|+|q|)*m) (by positivity) ord x y
  refine ⟨a,b,u,v,?_,fun i j => ⟨rate pm sm t l (h i j).1,rate pm sm t l (h i j).2⟩⟩
  have r : m/100 ≤ |a| := by nlinarith [abs_nonneg p,abs_nonneg q]
  nlinarith [sq_nonneg b,sq_abs a]
end Axes

theorem chooseAxes (P : Solid) (p q m : ℝ) (pm : 0<m) (sm : m ≤ 1)
    (_hp : |p|≤10^7) (_hq : |q|≤10^7) :
    ∃ a b : ℝ, |a-p| ≤ (1+|p|+|q|)*m/16 ∧ |b-q| ≤ (1+|p|+|q|)*m/16 ∧
      (m/100)^2 ≤ a^2+b^2 ∧ ∀ i j,
      let x := a*(P i 1-P j 1)-b*(P i 0-P j 0)
      let y := a*(P i 0-P j 0)+b*(P i 1-P j 1)
      (m/10^5)^2*(1+a^2+b^2)*x^2 ≤ (a^2+b^2)*y^2 ∧
      (m/10^5)^2*(1+a^2+b^2)*y^2 ≤ (a^2+b^2)*x^2 := by
  let X (i j : Vertex) := P i 0-P j 0
  let Y (i j : Vertex) := P i 1-P j 1
  rcases le_total |q| |p| with g|g
  · exact Axes.ordered pm sm g X Y
  obtain ⟨a,b,x,y,z,h⟩ := Axes.ordered pm sm g Y X
  rw [show 1+|q|+|p|=1+|p|+|q| by ring] at x y
  refine ⟨b,a,y,x,by linarith only [z],?_⟩
  intro i j
  have e := h i j
  change Axes.squared m b a (X i j) (Y i j)
  unfold Axes.squared at e ⊢
  rw [show (b*Y i j-a*X i j)^2 = (a*X i j-b*Y i j)^2 by ring,add_comm (b*X i j),
    add_comm (b^2),show 1+b^2+a^2 = 1+a^2+b^2 by ring]
  exact e
#print axioms chooseAxes
end Five.Tilt
