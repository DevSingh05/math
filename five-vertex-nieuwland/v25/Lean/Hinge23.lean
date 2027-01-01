import Opening23
/-! Eliminate the individual segment positions. After orienting the
segment, one support decreases and the other two share its increase. -/
noncomputable section
namespace Five.Hinge23
open Tetra FourVertex Real
set_option maxHeartbeats 4100000
set_option maxRecDepth 24000

abbrev Data := Vertex → ℝ
def peak (A : Data) := Finset.univ.sup' Finset.univ_nonempty A
def charge (A B C : Data) (p q : ℝ) (w : Data) :=
  peak (fun i => A i-w i) + peak (fun i => B i+p*w i) + peak (fun i => C i+q*w i)
def legal (K : ℝ) (w : Data) := ∀ i, 0≤w i ∧ w i≤K
def slide (A : Data) (K : ℝ) : Data :=
  fun i => max 0 (K+A i-peak A)
def adjust (A B : Data) (p : ℝ) := peak (fun i => B i+p*(A i-peak A))
def envelope (A B C : Data) (p q K : ℝ) :=
  peak A-K+max (peak B) (adjust A B p+p*K)+max (peak C) (adjust A C q+q*K)

variable {A B C : Data} {p q K L : ℝ} {w : Data}
lemma atMost (A : Data) (i) : A i≤peak A :=
  Finset.le_sup' A (Finset.mem_univ i)
lemma point (A : Data) : ∃ i,peak A=A i := by
  obtain ⟨i,_,k⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty A
  exact ⟨i,k⟩
lemma below (k : ∀ i,A i≤L) : peak A≤L := by
  obtain ⟨i,e⟩ := point A
  rw [e];exact k i

lemma allowed (A : Data) (k : 0≤K) : legal K (slide A K) := by
  intro i
  exact ⟨le_max_left _ _,max_le k (by linarith only [atMost A i])⟩

lemma first (A : Data) (k : 0≤K) :
    peak (fun i => A i-slide A K i)=peak A-K := by
  apply le_antisymm
  · apply below
    intro i
    have z : K+A i-peak A≤slide A K i := le_max_right _ _
    linarith only [z]
  obtain ⟨i,g⟩ := point A
  exact (sub_le_sub g.le (allowed A k i).2).trans (atMost (fun i => A i-slide A K i) i)

lemma second (A B : Data) (hp : 0≤p) (K : ℝ) :
    peak (fun i => B i+p*slide A K i) = max (peak B) (adjust A B p+p*K) := by
  apply le_antisymm
  · apply below
    intro i
    have z : B i+p*(A i-peak A)≤adjust A B p :=
      atMost (fun r => B r+p*(A r-peak A)) i
    simp only [slide,mul_max_of_nonneg _ _ hp,mul_zero,add_max,add_zero]
    exact max_le ((atMost B i).trans (le_max_left _ _))
      (le_trans (by linarith only [z] : B i+p*(K+A i-peak A)≤adjust A B p+p*K) (le_max_right _ _))
  apply max_le
  · apply below
    intro i
    exact (le_add_of_nonneg_right (mul_nonneg hp (show 0≤slide A K i from le_max_left _ _))).trans
      (atMost (fun r => B r+p*slide A K r) i)
  obtain ⟨i,g⟩ := point (fun r => B r+p*(A r-peak A))
  unfold adjust
  rw [g]
  apply le_trans _ (atMost (fun r => B r+p*slide A K r) i)
  linarith only [mul_le_mul_of_nonneg_left (show K+A i-peak A≤slide A K i from le_max_right _ _) hp]

lemma increase (A B : Data) (hp : 0≤p) (g : legal K w) :
    peak (fun i => B i+p*slide A K i) ≤ peak (fun i => B i+p*w i) +
      p*(peak (fun i => A i-w i)-(peak A-K)) := by
  let L := peak (fun i => A i-w i)
  have r (i) : A i-w i≤L := atMost (fun i => A i-w i) i
  have z : peak A-K≤L := by
    obtain ⟨i,e⟩ := point A
    exact (sub_le_sub e.le (g i).2).trans (r i)
  apply below
  intro i
  have m : slide A K i≤w i+(L-(peak A-K)) :=
    max_le (add_nonneg (g i).1 (sub_nonneg.mpr z)) (by linarith only [r i])
  have t := mul_le_mul_of_nonneg_left m hp
  have u := atMost (fun i => B i+p*w i) i
  unfold L at t
  linarith only [t,u]

theorem optimum (A B C : Data) (hp : 0≤p) (hq : 0≤q) (bal : p+q=1) (k : 0≤K) :
    IsLeast {r | ∃ w, legal K w ∧ charge A B C p q w=r} (envelope A B C p q K) := by
  constructor
  · refine ⟨slide A K,allowed A k,?_⟩
    rw [charge,first A k,second A B hp,second A C hq];rfl
  rintro _ ⟨w,g,rfl⟩
  unfold envelope
  rw [←second A B hp,←second A C hq]
  unfold charge
  linarith only [increase A B hp g,increase A C hq g,
    congrArg (fun x => x*(peak (fun i => A i-w i)-(peak A-K))) bal]

theorem exact (A B C : Data) (hp : 0≤p) (hq : 0≤q) (bal : p+q=1) (k : 0≤K) :
    (∃ w, legal K w ∧ charge A B C p q w ≤ L) ↔ envelope A B C p q K ≤ L := by
  have h := optimum A B C hp hq bal k
  constructor
  · rintro ⟨w,g,z⟩
    exact (h.2 (show charge A B C p q w ∈ _ from ⟨w,g,rfl⟩)).trans z
  intro l
  obtain ⟨w,g,e⟩ := h.1
  exact ⟨w,g,e.trans_le l⟩
#print axioms optimum
#print axioms exact
end Five.Hinge23
