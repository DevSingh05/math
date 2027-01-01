import Passage24
/-! A simultaneous certificate of robust fit and robust exclusion
of small spreads in the same pair of frames. -/
noncomputable section
namespace Five.StableWeights
open Tetra FourVertex Real Tetra.Expansion
open Center23 (shadow)
open Chord15 (base)
open Panel13 (pay)
open Mass24Limit (Fit)
set_option maxHeartbeats 4700000
set_option maxRecDepth 32000
variable {P Q : Solid} {A B C D : Space} {s b ε L R : ℝ} {z t : Plane} {l w : Vertex → ℝ}

def radius (z : Plane) (ε : ℝ) := (|z.1|+|z.2|)*ε

lemma control (f : Ortho2 A B) (near : ∀ i, ‖Q i-P i‖≤ε) (z : Plane) (i : Vertex) :
    |shadow Q A B z i-shadow P A B z i| ≤ radius z ε := by
  have k := (Halo.project_le f _ _).trans (near i)
  simp only [Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,max_le_iff] at k
  unfold Center23.shadow pay radius
  rw [add_sub_add_comm,←mul_sub,←mul_sub,add_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left k.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left k.2 (abs_nonneg _))

def necessary (P : Solid) (A B C D : Space) (s b ε L : ℝ) (t : Plane) :=
  ∀ (z : Plane) (a h : ℝ) (i : Vertex),
    (∀ j∈base,shadow P A B z j ≤ a) →
    shadow P A B z 3 ≤ h → shadow P A B z 4 ≤ h →
    s*shadow P C D z i+pay z t+(a-h)*L+min 0 (a-h)*b ≤ a+(1+s)*radius z ε

theorem bound (ab : Ortho2 A B) (cd : Ortho2 C D) (ps : 0<s)
    (near : ∀ i, ‖Q i-P i‖≤ε) (fit : Fit Q A B C D s t l w)
    (r : ∀ i,L≤l i ∧ l i≤L+b) :
    necessary P A B C D s b ε L t := by
  intro z a h i eq u v
  obtain ⟨d,d0,m,n,j,k⟩ := Mass24Limit.read fit z i
  obtain ⟨i0,_,e⟩ := Finset.exists_min_image (Finset.univ : Finset Vertex)
    (shadow Q A B z) Finset.univ_nonempty
  have top (i) := (abs_le.mp (control ab near z i)).2
  have d1 : d≤a+radius z ε :=
    (d0 (shadow Q A B z i0) _ (fun i g =>
      ⟨e i (Finset.mem_univ _),by linarith only [eq i g,top i]⟩)).2
  have d3 : shadow Q A B z 3 ≤ h+radius z ε := by linarith only [u,top 3]
  have d4 : shadow Q A B z 4 ≤ h+radius z ε := by linarith only [v,top 4]
  have cut : (a-h)*L+min 0 (a-h)*b ≤ (a-h)*l i := by
    rcases le_total 0 (a-h) with hm|hm
    · rw [min_eq_left hm,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (r i).1 hm
    rw [min_eq_right hm,←mul_add]
    exact mul_le_mul_of_nonpos_left (r i).2 hm
  have bot := mul_le_mul_of_nonneg_left (abs_le.mp (control cd near z i)).1 ps.le
  linarith only [k,cut,bot,mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_left d3 (sub_nonneg.mpr n),mul_le_mul_of_nonneg_left d4 m]

def restricted (Q : Solid) (A B C D : Space) (s b : ℝ) :=
  ∃ t l w L, 0≤L ∧ L+b≤1 ∧ Fit Q A B C D s t l w ∧ (∀ i,L≤l i ∧ l i≤L+b)

theorem robust (ab : Ortho2 A B) (cd : Ortho2 C D) (ps : 0<s) (pe : 0<ε)
    (gap : (1+s)*ε < R) (near : ∀ i, ‖Q i-P i‖≤ε)
    (good : ∀ i, ∀ e : Plane, ‖e‖≤R → s • shot C D (P i)+t+e ∈ panel P A B)
    (bad : ∀ L, 0≤L → L+b≤1 → ∀ y, ¬necessary P A B C D s b ε L y) :
    (∀ i, s • shot C D (Q i)+t∈interior (panel Q A B)) ∧
      ¬restricted Q A B C D s b := by
  constructor
  · intro i
    simpa using Halo.residual ab cd ps pe near good i 0 (by simpa using gap)
  rintro ⟨y,l,w,L,u,v,f,g⟩
  exact bad L u v y (bound ab cd ps near f g)
#print axioms bound
#print axioms robust
end Five.StableWeights
