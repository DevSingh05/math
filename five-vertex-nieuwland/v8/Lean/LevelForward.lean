import GridCriterion
import BoxNormal

/-! At a fine enough level a rounded node has either a local certificate,
or enough projection slack to contradict the value at an omitted minimizer. -/
noncomputable section
namespace Five.Box7
open Tetra FourVertex Meter Cells Passage5 Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

lemma screen_of_close {x y : Cells.E} {t : ℝ} (h : x ∈ core)
    (d : dist (Cells.geom y) (Cells.geom x) < 0.87*t) : screen y t := by
  obtain ⟨_,v,⟨i,g⟩,z⟩ := h
  have k (a : Vertex) : dist (geom y a) (geom x a) < 0.87*t :=
    (dist_le_pi_dist (geom y) (geom x) a).trans_lt d
  have u (a : Vertex) (b : Fin 3) : |ix y b a-ix x b a| ≤ 0.87*t := by
    have j := k a
    rw [dist_eq_norm] at j
    have e := ((geom y a - geom x a).norm_apply_le b).trans j.le
    rw [Real.norm_eq_abs] at e
    exact e
  refine ⟨?_,⟨i,?_⟩,?_⟩
  · have a : |y 1 - x 1| ≤ 0.87*t := u 2 1
    linarith only [v,abs_le.mp a]
  · have a := abs_sub (ix y 2 i) (ix y 2 i-ix x 2 i)
    rw [sub_sub_cancel] at a
    linarith only [g,a,u i 2]
  · intro j l
    have a := dist_triangle (geom y j) (geom x j) (geom y l)
    have b := dist_triangle (geom x j) (geom x l) (geom y l)
    rw [dist_comm (geom x l) (geom y l)] at b
    linarith only [a,b,k j,k l,z j l]

lemma rounded_core {x : Cells.E} {n : ℕ} (h : x ∈ core) (hn : 0 < (n:ℝ)) :
    ∃ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) ∧ screen (grid n q) (1/n) ∧
      dist (geom (grid n q)) (geom x) < 0.87*(1/(n:ℝ)) := by
  obtain ⟨q,g,d⟩ := Mesh.rounded hn h.1
  rw [show 0.87/(n:ℝ)=0.87*(1/n) by ring] at d
  exact ⟨q,g,screen_of_close h d,d⟩

lemma ratio {s t u : ℝ} (p : 0 < t) (k : t ≤ 1/8700000)
    (cmp : u ≤ s) (cap : s < 1.01) :
    u * (1+6090*t)/(1-6090*t) < s+13000*t := by
  have l : 0 < 1-6090*t := by linarith
  have base : 2*6090*s + 13000*6090*t < 13000 := by linarith
  rw [div_lt_iff₀ l]
  linarith only [mul_le_mul_of_nonneg_right cmp
      (by positivity : 0 ≤ 1+6090*t),mul_lt_mul_of_pos_right base p]

lemma from_remote {P Q : Solid} {t : ℝ} (full : Full P)
    (b : Metric.closedBall (centroid P) (1/7000) ⊆ hull P)
    (p : 0<t) (u : t ≤ 1/8700000)
    (d : dist Q P < 0.87*t) (fit : passes (hull Q) (Origin.scale+13000*t)) :
    Origin.scale < number (hull P) := by
  have pos : 0 < 6090*t := by positivity
  have lt : 6090*t < 1 := by linarith only [u]
  have dx : dist Q P < (6090*t)*(1/7000) := by linarith only [d]
  obtain ⟨l,r⟩ := Bracket.persist pos lt (Metric.ball_subset_closedBall.trans b) dx
  have q := Bracket.inflate (sub_pos.mpr lt) full l
  have high := Bracket.ceiling full q (sub_pos.mpr lt) (by positivity) l r
  have low : Origin.scale+13000*t ≤ number (hull Q) := le_csSup (bdd q) fit
  by_contra! bad
  have top : Origin.scale < 1.01 := by linarith only [endpoints.2]
  exact not_lt_of_ge (low.trans high) (ratio p u bad top)

theorem sufficient {w : ℝ} (stable : Stable w) {n : ℕ} (hn : 8700000 ≤ (n:ℝ))
    (h : level w n) : Sharp := by
  intro P full
  rcases lt_or_ge Origin.scale (number (hull P)) with gt|low
  · exact ⟨gt.le,fun bad => (gt.not_ge bad).elim⟩
  have sm : number (hull P) < 1.0073 := by linarith only [low,endpoints.2]
  obtain ⟨x,k,eq,back,b⟩ := normalize_deep full sm
  have pos : 0 < (n:ℝ) := by linarith
  have p : 0 < 1/(n:ℝ) := by positivity
  have u : 1/(n:ℝ) ≤ 1/8700000 := one_div_le_one_div_of_le (by norm_num) hn
  obtain ⟨q,g,s,d⟩ := rounded_core k pos
  rcases h q g s with near|fit
  · have dist0 : dist (geom (grid n q)) (geom x) < 0.0000001 := by linarith only [d,u]
    obtain ⟨a,c⟩ := stable _ _ dist0 near
    exact ⟨a.trans_eq eq,fun le => back (c (eq.trans_le le))⟩
  · have lt := from_remote (genuine k) b p u d fit
    exact (lt.not_ge (eq.trans_le low)).elim

#print axioms rounded_core
#print axioms from_remote
#print axioms sufficient
end Five.Box7
