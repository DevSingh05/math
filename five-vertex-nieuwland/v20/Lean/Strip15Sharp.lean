import Strip15Bands
/-! Sharp cost of the two choices of sign within the projected
parallelogram construction. The moving image may translate freely.
The fraction allocated to the oblique edge is arbitrary. -/
noncomputable section
namespace Five.Strip15
open Tetra Tetra.Expansion FourVertex Real Oblique14
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

def chart (P : Solid) (m e : ℝ) (i : Vertex) := P i 2 - m*(e*P i 1)

def fits (P : Solid) (m T s e : ℝ) : Prop :=
  ∃ a b β : ℝ, 0≤β ∧ β≤1 ∧ ∀ i : Vertex,
    (0 ≤ s*chart P m e i + a ∧ s*chart P m e i + a ≤ 1-β) ∧
    (0 ≤ s*(e*P i 1) + b ∧ s*(e*P i 1) + b ≤ β*T)

def works (P : Solid) (m T s : ℝ) := ∃ e : ℝ, e^2=1 ∧ fits P m T s e

variable {P : Solid} {m T W u v y q s e d : ℝ}

lemma expense (ok : fits P m T s e) (i j k l : Vertex) (pt : 0<T) :
    s*((chart P m e i-chart P m e j)*T+(e*P k 1-e*P l 1)) ≤ T := by
  obtain ⟨_,_,_,_,_,bound⟩ := ok
  have a := mul_le_mul_of_nonneg_right (bound i).1.2 pt.le
  have b := mul_nonneg (bound j).1.1 pt.le
  linarith only [a,b,(bound k).2.2,(bound l).2.1]

lemma from_budget {a h x p : ℝ} (g : Strip h u v y q W) (hs : 0<s)
    (eq : u+v=T) (cost : s*(W/T+bill T (|m| * W)) ≤ 1) :
    works (family a h x y u p q v) m T s := by
  let P := family a h x y u p q v
  have pt : 0<T := (add_pos g.pu g.pv).trans_eq eq
  obtain ⟨e,se,c⟩ := switch (a:=a) (x:=x) (p:=p) (m:=m) g le_rfl
  have w := g.pos
  let β := s*(W/T)
  have pb : 0<β := by unfold β;positivity
  have d : 0<bill T (|m| * W) := lt_of_lt_of_le
    (by positivity : 0 < T+|m| * W/2) (le_max_left _ _)
  have hb : β≤1 := by unfold β;linarith only [cost,mul_pos hs d]
  obtain ⟨i,_,ci⟩ := Finset.exists_min_image Finset.univ (chart P m e) Finset.univ_nonempty
  obtain ⟨j,_,cj⟩ := Finset.exists_min_image Finset.univ (fun l => e*P l 1) Finset.univ_nonempty
  refine ⟨e,se,-s*chart P m e i,-s*(e*P j 1),β,pb.le,hb,fun k => ⟨⟨?_,?_⟩,?_,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_left (ci k (Finset.mem_univ _)) hs.le]
  · have u : chart P m e k - chart P m e i ≤ bill T (|m| * W) := eq ▸ c k i
    unfold β
    linarith only [cost,mul_le_mul_of_nonneg_left u hs.le]
  · linarith only [mul_le_mul_of_nonneg_left (cj k (Finset.mem_univ _)) hs.le]
  · have gap : e*P k 1-e*P j 1 ≤ W := by
      rcases sq_eq_one_iff.mp se with r|r
      · rw [r,one_mul,one_mul];exact g.gap k j
      rw [r];linarith only [show P j 1-P k 1 ≤ W from g.gap j k]
    unfold β
    rw [mul_assoc,div_mul_cancel₀ _ pt.ne']
    linarith only [mul_le_mul_of_nonneg_left gap hs.le]

def uniform (T W m s : ℝ) : Prop :=
  ∀ (u v y q : ℝ), 0<u → 0<v → u+v=T → 0≤y → y≤W → 0≤q → q≤W →
    works (family 0.5 W 0 y u (m*T) q v) m T s

theorem sharp (pt : 0<T) (pw : 0<W) (pm : 0≤m) (ps : 0<s) :
    uniform T W m s ↔ s*(W/T+bill T (m*W)) ≤ 1 := by
  constructor
  · intro all
    rw [bill,←max_add_add_left,mul_max_of_nonneg _ _ ps.le,max_le_iff]
    constructor
    · rw [←mul_le_mul_iff_left₀ pt,one_mul]
      have rewrite : s*(W/T+(T+m*W/2))*T=s*(W+(T+m*W/2)*T) := by field_simp
      rw [rewrite]
      by_contra! fail
      let gap := s*(W+(T+m*W/2)*T)-T
      have hg : 0 < gap := sub_pos.mpr fail
      let t := min (T/2) (gap/(2*s*T))
      have tt : t<T := lt_of_le_of_lt (min_le_left _ _) (by linarith only [pt])
      have bound : t*(2*s*T) ≤ gap := (le_div_iff₀ (by positivity : 0<2*s*T)).mp
        (min_le_right _ _)
      obtain ⟨e,sg,ok⟩ := all t (T-t) 0 (W/2) (by unfold t;positivity)
        (sub_pos.mpr tt) (by ring) le_rfl pw.le (by positivity) (by linarith only [pw])
      unfold gap at bound
      rcases sq_eq_one_iff.mp sg with he|he
      · have f := expense ok 4 2 2 0 pt
        norm_num [he,chart,family] at f
        linarith only [f,bound,fail]
      have f := expense ok 4 0 0 2 pt
      norm_num [he,chart,family] at f
      linarith only [f,bound,fail]
    · rw [←mul_le_mul_iff_left₀ pt,one_mul]
      have rewrite : s*(W/T+(m*W+T/2))*T=s*(W+(m*W+T/2)*T) := by field_simp
      rw [rewrite]
      obtain ⟨e,sg,ok⟩ := all (T/2) (T/2) 0 0 (by positivity)
        (by positivity) (by ring) le_rfl pw.le le_rfl pw.le
      rcases sq_eq_one_iff.mp sg with he|he
      · have f := expense ok 4 2 2 0 pt
        norm_num [he,chart,family] at f
        linarith only [f]
      have f := expense ok 2 3 0 2 pt
      norm_num [he,chart,family] at f
      linarith only [f]
  intro b u v y q pu pv eq yl yh ql qh
  have g : Strip W u v y q W := ⟨pw,pu,pv,0,le_rfl,by linarith,yl,by linarith,ql,by linarith⟩
  apply from_budget g ps eq
  rwa [abs_of_nonneg pm]

#print axioms sharp
end Five.Strip15
