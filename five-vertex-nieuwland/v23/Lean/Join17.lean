import Tip17
/-! A larger certificate on the next height band. The proof uses
the original variable translation and tests its enlarged box afresh. -/
noncomputable section
namespace Five.Tip17
open Tetra FourVertex Box7 Box7.Pack Cells Trial16
set_option maxHeartbeats 12500000
set_option maxRecDepth 35000

def wing : Box :=
  ⟨fun i => if i=0 then 499844141166 else center i - (if i=1 then 90000000 else 10000000),
   fun i => center i + (if i=0 then -11250000 else if i=1 then -30000000 else 10000000)⟩

theorem checked : Twin11.wins wing :=
  Twin11.leaf Wing.camera1 (by decide +kernel) (by decide +kernel)

lemma band {x : Cells.E} (a : allowed x) (s : small x) (lo : 0.8659354≤x 1)
    (hi : x 1 ≤ 0.8659954) (left : x 0 ≤ 1/2) : Twin11.success (geom x) := by
  have apex : (499844141166:ℝ) ≤ 1000000000000*x 0 := by
    by_contra! k
    nlinarith only [a.2.1,lo,k,sq_nonneg (x 0-0.499844141166),
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.8659354) lo 2]
  have lim (i : Fin 8) (p : i≠0) (q : i≠1) :
      |1000000000000*x i-center i|≤10000000 := by
    rw [anchor,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000000000)]
    linarith only [s i p q]
  rcases le_total (1000000000000*x 0) 499988750000 with l|l
  · apply checked
    intro i
    by_cases e : i=0
    · subst i;norm_num [wing,center];constructor <;> linarith only [apex,l]
    by_cases f : i=1
    · subst i;norm_num [wing,center];constructor <;> linarith only [lo,hi]
    have v := abs_le.mp (lim i e f)
    simp [wing,e,f];constructor <;> linarith only [v]
  apply win1
  intro i
  by_cases e : i=0
  · subst i;norm_num [slab,center];constructor <;> linarith only [left,l]
  by_cases f : i=1
  · subst i;norm_num [slab,center];constructor <;> linarith only [lo,hi]
  have v := abs_le.mp (lim i e f)
  norm_num [slab,f];constructor <;> linarith only [v]

lemma flip {x : Cells.E} (g : small x) : small (mirror x) := by
  intro i h0 h1
  have h := g i h0 h1
  have r : |mirror x i-tip i|=|x i-tip i| := by
    fin_cases i
    · exact False.elim (h0 rfl)
    · exact False.elim (h1 rfl)
    all_goals first | rfl | rw [←abs_neg (x _ - tip _)];congr 1;norm_num [mirror,tip];ring
  rw [r];exact h

theorem middle {x : Cells.E} (a : allowed x) (s : small x) (lo : 0.8659354≤x 1)
    (hi : x 1 ≤ 0.8659954) : 1.00722384≤number (hull (geom x)) := by
  rcases le_total (x 0) (1/2) with b|b
  · exact (band a s lo hi b).2.1
  rw [←reflected x]
  have p : 1-mirror x 0=x 0 := by simp [mirror]
  have q : mirror x 1=x 1 := rfl
  have h : mirror x 0≤1/2 := by change 1-x 0≤1/2;linarith
  have k : allowed (mirror x) := by
    refine ⟨a.2.1,?_,a.2.2⟩
    rw [p,q];exact a.1
  exact (band k (flip s) lo hi h).2.1
#print axioms checked
#print axioms middle
end Five.Tip17
