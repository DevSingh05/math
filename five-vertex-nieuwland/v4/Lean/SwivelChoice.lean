import SwivelDefs

/-! A discrete choice of transverse coordinates near any prescribed pair.
There are 21 offsets, with at most one excluded by each unordered pair
and each choice of a small component. -/
noncomputable section
namespace Five.Swivel
set_option maxHeartbeats 2500000
namespace Axes

def trial (q m : ℝ) (i : Fin 21) := q + m*((i.val:ℝ)-10)/16

theorem near {q m : ℝ} (p : 0 < m) (i : Fin 21) :
    |trial q m i-q| ≤ (5*m/8) := by
  have e : (i.val:ℝ) ≤ 20 := by exact_mod_cast (show i.val ≤ 20 by omega)
  have w : 0 ≤ (i.val:ℝ) := by positivity
  rw [trial,add_sub_cancel_left,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left e p.le,mul_nonneg p.le w]

theorem gap {q m : ℝ} (p : 0 < m) (i j : Fin 21) (ne : i ≠ j) :
    m/16 ≤ |trial q m i-trial q m j| := by
  unfold trial
  rcases lt_or_gt_of_ne ne with lt|lt
  · have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left e p.le]) (neg_le_abs _)
  · have e : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from lt)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left e p.le]) (le_abs_self _)

def bad (a b m X Y : ℝ) : Prop :=
   |a*X-b*Y| < (m/(80 * |a|)) * |a*Y+b*X|

lemma estimate {a b m X Y : ℝ} (p : 0 < m) (s : m ≤ 2 * |a|)
    (pa : 0 < |a|) (rel : |b| ≤ |a|)
    (h : bad a b m X Y) :
    |a*X-b*Y| < m/34 * |Y| := by
  have main : |a| * |X| ≤ |a*X-b*Y|+|a| * |Y| := by
    have g := abs_add_le (a*X-b*Y) (b*Y)
    rw [sub_add_cancel,abs_mul a X,abs_mul b Y] at g
    exact g.trans (add_le_add_right (mul_le_mul_of_nonneg_right rel (abs_nonneg _)) _)
  have alt : |a*Y+b*X| ≤ |a| * |Y|+|a| * |X| := by
    have g := abs_add_le (a*Y) (b*X)
    rw [abs_mul,abs_mul] at g
    exact g.trans (add_le_add_right (mul_le_mul_of_nonneg_right rel (abs_nonneg _)) _)
  unfold bad at h
  have small : |a| * |X| < 1.1 * |a| * |Y| := by
    have r := mul_le_mul_of_nonneg_right
      (show m/(80* |a|) ≤ 1/40 by rw [div_le_iff₀ (by positivity : 0 < 80* |a|)];linarith only [s,pa]) (abs_nonneg (a*Y+b*X))
    linarith only [main,h,alt,r,mul_nonneg pa.le (abs_nonneg Y)]
  have k : |a*Y+b*X| ≤ 2.1 * |a| * |Y| := by
    linarith only [alt,small]
  apply h.trans_le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left k p.le,
    mul_nonneg (mul_nonneg p.le pa.le) (abs_nonneg Y)]

lemma exclusive {a q m X Y : ℝ} (p : 0 < m) (s : m ≤ 2 * |a|)
    (pa : 0 < |a|)
    (rel : ∀ k, |trial q m k| ≤ |a|) {i j : Fin 21}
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
  (m/(80 * |a|)) * |a*Y-b*X| ≤ |a*X+b*Y| ∧ (m/(80 * |a|)) * |a*X+b*Y| ≤ |a*Y-b*X|

abbrev Pair := {p : Vertex × Vertex // p.1 < p.2}

lemma symmetric (m a b x y : ℝ) (h : good m a b (-x) (-y)) : good m a b x y := by
  unfold good at *
  rwa [show a * (-y) - b * (-x) = -(a*y-b*x) by ring,
      show a * (-x) + b * (-y) = -(a*x+b*y) by ring,abs_neg,abs_neg] at h

theorem choose {p q m : ℝ} (pm : 0 < m) (pq : |q| ≤ |p|)
    (x y : Vertex → Vertex → ℝ) (xx : ∀ i j, x j i = -x i j)
    (yy : ∀ i j, y j i = -y i j) :
    ∃ a b : ℝ, |a-p| ≤ (5*m/8) ∧ |b-q| ≤ (5*m/8) ∧ |a| = |p|+(5*m/8) ∧ |b| ≤ |a| ∧
      ∀ i j, good m a b (x i j) (y i j) := by
  obtain ⟨a,e,f⟩ : ∃ a : ℝ, |a-p| ≤ (5*m/8) ∧ |a| = |p|+(5*m/8) := by
    rcases le_total p 0 with r|r
    · refine ⟨p-(5*m/8),?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonpos r,abs_of_nonpos (by linarith : p-(5*m/8) ≤ 0)];ring
    · refine ⟨p+(5*m/8),?_,?_⟩
      · rw [abs_le];constructor <;> linarith
      · rw [abs_of_nonneg r,abs_of_nonneg (by linarith : 0 ≤ p+(5*m/8))]
  have ap : 0 < |a| := by linarith [abs_nonneg p]
  have au : m ≤ 2* |a| := by linarith [abs_nonneg p]
  have h (k) : |trial q m k| ≤ |a| := by
    have t := abs_add_le (trial q m k-q) q
    rw [sub_add_cancel] at t
    linarith only [t,pq,f,near (q:=q) pm k]
  have hit : ∃ k, ∀ w : Pair, good m a (trial q m k) (x w.val.1 w.val.2) (y w.val.1 w.val.2) := by
    by_contra! neg
    let issue (k : Fin 21) (c : Pair × Bool) :=
      let u := x c.1.val.1 c.1.val.2
      let v := y c.1.val.1 c.1.val.2
      bad a (trial q m k) m (if c.2 then u else v) (if c.2 then -v else u)
    have witness (k : Fin 21) : ∃ c, issue k c := by
      obtain ⟨⟨⟨i,j⟩,ij⟩,u⟩ := neg k
      unfold good at u
      rcases not_and_or.mp u with l|r
      · refine ⟨(⟨(i,j),ij⟩,true),?_⟩
        change bad a (trial q m k) m (x i j) (-y i j)
        rw [bad,mul_neg,sub_neg_eq_add,mul_neg,neg_add_eq_sub,
          abs_sub_comm]
        exact lt_of_not_ge l
      · exact ⟨(⟨(i,j),ij⟩,false),lt_of_not_ge r⟩
    choose idx hi using witness
    have inj : Function.Injective idx := by
      intro i j ij
      have g := hi i
      rw [ij] at g
      exact exclusive pm au ap (fun k => by linarith only [h k,ap]) g (hi j)
    have nn := Fintype.card_le_of_injective idx inj
    exact (show ¬Fintype.card (Fin 21) ≤ Fintype.card (Pair × Bool) by decide +kernel) nn
  obtain ⟨k,g⟩ := hit
  refine ⟨a,trial q m k,e,near pm k,f,h k,?_⟩
  intro i j
  rcases lt_trichotomy i j with l|rfl|l
  · exact g ⟨(i,j),l⟩
  · have u : x i i=0 := by linarith only [xx i i]
    have v : y i i=0 := by linarith only [yy i i]
    simp [good,u,v]
  · apply symmetric
    rw [←xx,←yy]
    exact g ⟨(j,i),l⟩

end Axes
end Five.Swivel
