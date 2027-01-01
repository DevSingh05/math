import Oblique14

/-! Choose the more distant end of the base as origin. The resulting
bound has no constraint on the distance between the two pole feet. -/
noncomputable section
namespace Five.Oblique14
open Tetra FourVertex Tetra.Expansion Real
set_option maxHeartbeats 5300000
set_option maxRecDepth 30000
variable {h a t b s : ℝ}

lemma radial (b0 : 3 ≤ b) (t0 : 1/2 ≤ t) (t1 : t ≤ 1) :
    b^2+0.48*t^2 ≤ b*radius t b := by
  have p : 0<b := by linarith
  have r : 0 < radius t b := p.trans_le (length p)
  have sq : radius t b ^ 2 = t^2+b^2 := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq]
  have k : 0.2304*t^2 ≤ 0.04*b^2 := by nlinarith only [b0,t0,t1]
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg t)]

lemma efficient (b0 : 3≤b) (t0 : 1/2≤t) (t1 : t≤1) (hu : h≤0.8661)
    (ps : 1 ≤ s) (sm : s*(0.5*b+0.8661*b^2) ≤ b^2+0.3365) :
    s ≤ rate h t b := by
  have p : 0<b := by linarith
  have z : 0≤t*(1-t) := mul_nonneg (by linarith) (by linarith)
  have k : 0<limit h t b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1.5) (le_max_left _ _)
  rw [rate,le_div_iff₀ k]
  apply le_of_mul_le_mul_left _ p
  apply le_trans _ (radial b0 t0 t1)
  have m : b*limit h t b ≤ 0.5*b+0.8661*(b^2-t*(1-t)) := by
    unfold limit
    rw [mul_max_of_nonneg _ _ p.le]
    apply max_le
    · nlinarith only [b0,sq_nonneg (t-1/2)]
    rw [mul_add,mul_div_cancel₀ _ p.ne']
    linarith only [mul_le_mul_of_nonneg_right hu
      (show 0 ≤ b^2-t*(1-t) by nlinarith only [b0,sq_nonneg (t-1/2)])]
  have l : 0.3365 ≤ 0.8661*(t*(1-t))+0.48*t^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1),t0]
  linarith only [mul_le_mul_of_nonneg_left m (show 0≤s by linarith),sm,l,
    mul_le_mul_of_nonneg_right ps z]

lemma reversed {x y : ℝ} (v : reach a h x y) : reach (1-a) h (1-x) y := by
  obtain ⟨l,u,x,z⟩ := v
  exact ⟨l,u,by linarith,by linarith⟩

theorem bound {Q : Solid} (f : Meter.Full Q) (p : Q 0 = !₂[0,0,0]) (q : Q 1= !₂[1,0,0])
    (av : 0≤a ∧ a≤1) (ph : 0<h) (hu : h≤0.8661)
    (hullXY : ∀ i, reach a h (Q i 0) (Q i 1))
    (peak : ∃ i, |Q i 2|=b) (b0 : 3≤b)
    (ps : 1 ≤ s) (sm : s*(0.5*b+0.8661*b^2) ≤ b^2+0.3365) :
    s ≤ number (hull Q) := by
  have trial {V : Solid} {r : ℝ} (dim : Meter.Full V) (v : V 0 = !₂[0,0,0]) (w : V 1= !₂[1,0,0])
      (ar : 0≤r ∧ r≤1) (mass : ∀ i, reach r h (V i 0) (V i 1)) (j : Vertex)
      (val : |V j 2|=b) (l : 1/2 ≤ V j 0) : s ≤ number (hull V) := by
    have u := mass j
    have right : V j 0 ≤ 1 := by
      apply le_of_mul_le_mul_left _ ph
      rw [mul_one]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ar.2) u.1)) u.2.2.2
    have high := efficient b0 l right hu ps sm
    obtain ⟨e,se,ve⟩ : ∃ e : ℝ, e^2=1 ∧ e*V j 2=b := by
      rcases le_total 0 (V j 2) with g|g
      · exact ⟨1,by norm_num,by rw [one_mul,←val,abs_of_nonneg g]⟩
      exact ⟨-1,by norm_num,by rw [neg_one_mul,←val,abs_of_nonpos g]⟩
    have m : 2*V j 0*h ≤ b := by linarith only [mul_le_mul_of_nonneg_right right ph.le,hu,b0]
    exact high.trans (Five.lower dim ((zero_lt_one.trans_le ps).trans_le high)
      (fit (by linarith : 0<b) ph ar m se v w ⟨j,rfl,ve⟩ mass))
  obtain ⟨i,v⟩ := peak
  rcases le_total (1/2) (Q i 0) with l|l
  · exact trial f p q av hullXY i v l
  let σ := Equiv.swap (0:Vertex) 1
  let V : Solid := fun j => Zone.flipX (Q (σ j))
  have e (j : Vertex) : V j = !₂[1-Q (σ j) 0,Q (σ j) 1,Q (σ j) 2] := Zone.flipX_at _
  have r : Meter.Full (Q ∘ σ) := by unfold Meter.Full;rw [Meter.reindex];exact f
  have g : Meter.Full V := by
    have a := Meter.full_move r Zone.flipX (by norm_num : (0:ℝ)<1)
    unfold V;simpa [Function.comp_apply] using a
  have eq : number (hull V)=number (hull Q) := by
    have a := Move.rebase Zone.flipX (by norm_num : (1:ℝ)≠0) (Q ∘ σ)
    rw [Meter.reindex] at a
    unfold V;simpa [Function.comp_apply] using a
  rw [←eq]
  refine trial g (by rw [e];simp [σ,q]) (by rw [e];simp [σ,p])
    (show 0 ≤ 1-a ∧ 1-a ≤ 1 by constructor <;> linarith) ?_ (σ.symm i) ?_ ?_
  · intro j
    rw [e];simpa using reversed (hullXY (σ j))
  · rw [e];simpa using v
  rw [e];simp;linarith only [l]
#print axioms bound
end Five.Oblique14
