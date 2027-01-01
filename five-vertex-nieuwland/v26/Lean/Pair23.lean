import Pair23Fit
/-! The exact scale from all pair tests, and even all directional
widths, strictly exceeds the true optimum in these fixed frames. -/
noncomputable section
namespace Five.Pair23
open Tetra FourVertex Tetra.Expansion Real Oblique14 Triple22
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000

variable {t s : ℝ}

/-- A bound on every directed pairwise difference in every direction. -/
def widths (W : Vertex → Plane) (s : ℝ) :=
  ∀ (n : Plane) (i j : Vertex), ∃ k l : Vertex,
    s*(pay n (W i)-pay n (W j)) ≤ pay n (H k)-pay n (H l)

lemma test {M : ℝ} {n z : Plane} (p : z ∈ K)
    (b : ∀ i : Vertex, pay n (H i) ≤ M) : pay n z ≤ M :=
  Pentagon22.bound (G:=Set.range H) (by rintro _ ⟨i,rfl⟩;exact b i) p

theorem widths_of_pairs {W : Vertex → Plane} (p : pairs K W s) : widths W s := by
  intro n i j
  obtain ⟨w,wi,wj⟩ := p i j
  obtain ⟨k,_,mk⟩ := Finset.exists_max_image Finset.univ (fun t => pay n (H t)) Finset.univ_nonempty
  obtain ⟨l,_,ml⟩ := Finset.exists_max_image Finset.univ (fun t => pay (-n) (H t)) Finset.univ_nonempty
  have a := test (n:=n) (M:=pay n (H k)) wi (fun z => mk z (Finset.mem_univ _))
  have b := test (n:=-n) (M:=pay (-n) (H l)) wj (fun z => ml z (Finset.mem_univ _))
  refine ⟨k,l,?_⟩
  simp only [pay,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at a b ⊢
  linarith only [a,b]

theorem width_limit (l : 3/4≤t) (p : widths (V t) s) : s ≤ pairScale t := by
  obtain ⟨k,j,g⟩ := p (1,1) 4 2
  have a : pay (1,1) (H k) ≤ 1 := by fin_cases k <;> norm_num [pay,H]
  have b : 0 ≤ pay (1,1) (H j) := by fin_cases j <;> norm_num [pay,H]
  rw [pairScale,le_div_iff₀ (by linarith : 0<24+8*t)]
  have h := g.trans (show pay (1,1) (H k)-pay (1,1) (H j) ≤ 1 by linarith)
  norm_num [pay,V,raw] at h
  linarith only [h]

/-- The three moving points 1, 4 and 3 already impose the full bound. -/
theorem active (l : 3/4≤t) (w : Plane)
    (one : s • V t 1+w ∈ K) (four : s • V t 4+w ∈ K)
    (three : s • V t 3+w ∈ K) : s ≤ fullScale t := by
  have a := test (n:=(1,-3)) (M:=1) one (by intro i;fin_cases i <;> norm_num [pay,H])
  have b := test (n:=(1,1)) (M:=1) four (by intro i;fin_cases i <;> norm_num [pay,H])
  have c := test (n:=(-3,1)) (M:=1) three (by intro i;fin_cases i <;> norm_num [pay,H])
  rw [fullScale,le_div_iff₀ (by linarith : 0<31+8*t)]
  norm_num [pay,V,raw] at a b c
  linarith only [a,b,c]

theorem thresholds (l : 3/4≤t) (u : t≤5/4) :
    IsGreatest {s | pairs K (V t) s} (pairScale t) ∧
    IsGreatest {s | widths (V t) s} (pairScale t) ∧
    IsGreatest {s | fit K (V t) s} (fullScale t) := by
  have g := pair_fit l u
  refine ⟨⟨g,fun _ p => width_limit l (widths_of_pairs p)⟩,
    ⟨widths_of_pairs g,fun _ p => width_limit l p⟩,whole_fit l u,?_⟩
  rintro s ⟨w,h⟩
  exact active l w (h 1) (h 4) (h 3)

/-- Both projections have five vertices throughout the interval.
At scale 35/34 every pair fits. At scale one the active triple fails. -/
theorem pentagons (l : 3/4≤t) (u : t≤5/4) :
    Meter.Full (P t) ∧ Passage5.Extreme (P t) ∧
    Ortho2 A B ∧ Ortho2 C D ∧
    (∀ i, shot A B (P t i)=H i) ∧ (∀ i, shot C D (P t i)=V t i) ∧
    exposed H ∧ exposed (V t) ∧
    IsGreatest {s | pairs K (V t) s} (35/(24+8*t)) ∧
    IsGreatest {s | widths (V t) s} (35/(24+8*t)) ∧
    IsGreatest {s | fit K (V t) s} (35/(31+8*t)) ∧
    35/34 ≤ pairScale t ∧ fullScale t ≤ 35/37 := by
  obtain ⟨a,b,h,v⟩ := frames t
  obtain ⟨p,q,g⟩ := thresholds l u
  refine ⟨full l,extreme t,a,b,h,v,host,moving l u,p,q,g,?_,?_⟩
  · rw [pairScale,le_div_iff₀ (by linarith : 0<24+8*t)]
    linarith
  rw [fullScale,div_le_iff₀ (by linarith : 0<31+8*t)]
  linarith

lemma shrink {x w : Plane} {S : ℝ} (pos : 0<S) (lo : 0≤s) (hi : s≤S)
    (k : S • x+w ∈ K) : s • x+(s/S) • w ∈ K := by
  have z : (0:Plane)∈K := subset_convexHull ℝ _ ⟨0,by simp [H]⟩
  have a : 0 ≤ s/S := div_nonneg lo pos.le
  have b : 0 ≤ 1-s/S := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using hi))
  have g := (convex_convexHull ℝ (Set.range H)) k z a b (by ring)
  rw [smul_add,smul_smul,div_mul_cancel₀ _ pos.ne',smul_zero,add_zero] at g
  exact g

theorem counter (l : 3/4≤t) (u : t≤5/4) :
    pairs K (V t) (35/34) ∧ widths (V t) (35/34) ∧
    ∀ s, 1≤s → ¬fit K (V t) s := by
  have h := thresholds l u
  have a : 35/34 ≤ pairScale t := by
    rw [pairScale,le_div_iff₀ (by linarith : 0<24+8*t)]
    linarith
  have b : fullScale t ≤ 35/37 := by
    rw [fullScale,div_le_iff₀ (by linarith : 0<31+8*t)]
    linarith
  have z : 0 < pairScale t := lt_of_lt_of_le (by norm_num) a
  have small : pairs K (V t) (35/34) := by
    intro i j
    obtain ⟨w,c,d⟩ := pair_fit l u i j
    exact ⟨_,shrink z (by norm_num) a c,shrink z (by norm_num) a d⟩
  refine ⟨small,widths_of_pairs small,?_⟩
  intro s hs k
  have m : s ≤ fullScale t := h.2.2.2 k
  linarith

#print axioms counter
#print axioms active
#print axioms thresholds
#print axioms pentagons
end Five.Pair23
