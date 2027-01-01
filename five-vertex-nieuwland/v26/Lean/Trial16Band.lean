import Trial16Join
/-! The wings and slabs fit together on shared real cut faces.
The symmetric copy reflects the equator and both pole abscissas. -/
noncomputable section
namespace Five.Trial16
open Tetra FourVertex Box7 Real Cells
set_option maxHeartbeats 8500000
set_option maxRecDepth 46000

lemma slice0 : works 10000000 30000000 :=
  merge win0 Wing.widen0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice1 : works 30000000 90000000 :=
  merge win1 Wing.widen1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice2 : works 90000000 243000000 :=
  merge win2 Wing.widen2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice3 : works 243000000 656100000 :=
  merge win3 Wing.widen3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice4 : works 656100000 1771470000 :=
  merge win4 Wing.widen4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice5 : works 1771470000 4782969000 :=
  merge win5 Wing.widen5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice6 : works 4782969000 12914016000 :=
  merge win6 Wing.widen6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice7 : works 12914016000 32285040000 :=
  merge win7 Wing.widen7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice8 : works 32285040000 64570080000 :=
  merge win8 Wing.widen8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice9 : works 64570080000 106540632000 :=
  merge win9 Wing.widen9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice10 : works 106540632000 197100169000 :=
  merge win10 Wing.widen10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice11 : works 197100169000 325215279000 :=
  merge win11 Wing.widen11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
lemma slice12 : works 325215279000 857425400000 :=
  merge win12 Wing.widen12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem entire : works 10000000 857425400000 :=
  (union slice0 (union slice1 (union slice2 (union slice3 (union slice4 (union slice5 (union slice6 (union slice7 (union slice8 (union slice9 (union slice10 (union slice11 slice12))))))))))))

def allowed (x : Cells.E) :=
    x 0^2+x 1^2≤1 ∧ (1-x 0)^2+x 1^2≤1 ∧ 0.0086≤x 1

def mirror (x : Cells.E) : Cells.E :=
  ![1-x 0,x 1,1-x 2,x 3,x 4,1-x 5,x 6,x 7]

lemma turn {x : Cells.E} (g : near x) : near (mirror x) := by
  intro i h0 h1
  have h := g i h0 h1
  have r : |mirror x i-tip i|=|x i-tip i| := by
    fin_cases i
    · exact False.elim (h0 rfl)
    · exact False.elim (h1 rfl)
    all_goals first | rfl | rw [←abs_neg (x _ - tip _)];congr 1;norm_num [mirror,tip];ring
  rw [r];exact h

lemma reflected (x : Cells.E) : number (hull (geom (mirror x)))=number (hull (geom x)) := by
  let σ := Equiv.swap (0:Vertex) 1
  have e : geom (mirror x) = fun i => Zone.flipX (geom x (σ i)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Zone.flipX_at,geom,data,σ,Equiv.swap_apply_def,mirror]
  have f := Move.rebase Zone.flipX (by norm_num : (1:ℝ)≠0) (geom x ∘ σ)
  rw [Meter.reindex] at f
  rw [e]
  simpa [Function.comp_apply] using f

theorem lower {x : Cells.E} (a : allowed x) (g : near x) (u : x 1≤0.8660154) :
    1.00722384 ≤ number (hull (geom x)) := by
  have l : (10000000:ℤ) ≤ drop x := by unfold drop;push_cast;linarith only [u]
  have r : drop x ≤ (857425400000:ℤ) := by unfold drop;push_cast;linarith only [a.2.2]
  rcases le_total (x 0) (1/2) with b|b
  · exact (entire x b a.2.1 g l r).2.1
  rw [←reflected x]
  have p : 1-mirror x 0=x 0 := by simp [mirror]
  have q : mirror x 1=x 1 := rfl
  have h : mirror x 0≤1/2 := by change 1-x 0≤1/2;linarith
  have k : (1-mirror x 0)^2+mirror x 1^2≤1 := by rw [p,q];exact a.1
  exact (entire (mirror x) h k (turn g) l r).2.1

def poleTube (x : Cells.E) :=
  allowed x ∧ ∀ i : Fin 8, i ≠ 0 → i ≠ 1 →
    |x i-tip i| ≤ if 0.8660154 ≤ x 1 then 0.00001 else
                   min 0.0128 ((0.8660254-x 1)/10)

theorem height {x : Cells.E} (b : poleTube x) : rigid (geom x) := by
  by_cases h : 0.8660154≤x 1
  · apply close
    intro i
    have l := b.1.1
    have r := b.1.2.1
    by_cases e : i=0
    · subst i;norm_num [tip,abs_le];constructor <;>
        nlinarith only [h,l,r,sq_nonneg (x 0-1/2)]
    by_cases z : i=1
    · subst i;norm_num [tip,abs_le];constructor <;>
        nlinarith only [h,l,r,sq_nonneg (x 0-1/2)]
    simpa [e,h] using b.2 i e z
  have n : near x := by
    intro i p q
    simpa [h] using b.2 i p q
  exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2])
    (lower b.1 n (not_le.mp h).le))
#print axioms entire
#print axioms lower
#print axioms height
end Five.Trial16
