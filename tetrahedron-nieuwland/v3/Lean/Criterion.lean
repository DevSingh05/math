import Thin
noncomputable section
namespace Passage
open Real
set_option maxHeartbeats 3000000

def Crit (x h s a : ℝ) : Prop := ∀ k z : ℝ, k=x ∨ k=1-x → z^2+a^2 ≤ 1 → s*(k*a+h*z)<1

theorem placeCut {x h s L b a : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    
    (ok : Triangle L b a) (cert : Crit x h s a) (base : 2*s*h < 1) (vert : 3*s^2 < 4) :
    ∃ X Y : ℝ, Interior x h X Y ∧ Interior x h (X+s*h*L) Y ∧
      Interior x h (X+s*h*b) (Y+s*h*a) := by
  obtain ⟨ha,hL⟩ := altitude ok
  obtain ⟨hl,hb,hb',hp,p,r⟩ := ok
  have h0 : 0 < 1-s*h*L := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ s*h by positivity)]
  have h1 : 0 < 1-(1-x)*(s*a)-s*h*b := by linarith [cert (1-x) b (Or.inr rfl) p]
  have h2 : x*(s*a)-s*h*b < 1-s*h*L := by linarith [cert x (L-b) (Or.inl rfl) r]
  have h3 : x*(s*a)-s*h*b < 1-(1-x)*(s*a)-s*h*b := by
    have m := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    nlinarith [sq_nonneg (s*a-1)]
  let lo := max 0 (x*(s*a)-s*h*b)
  let hi := min (1-s*h*L) (1-(1-x)*(s*a)-s*h*b)
  have sep : lo < hi := max_lt (lt_min h0 h1) (lt_min h2 h3)
  let e := (hi-lo)/3
  have he : 0 < e := by unfold e; linarith
  have m1 : lo+2*e < 1-s*h*L := by
    unfold e; linarith [show hi ≤ 1-s*h*L from min_le_left _ _]
  have m2 : lo+2*e < 1-(1-x)*(s*a)-s*h*b := by
    unfold e; linarith [show hi ≤ 1-(1-x)*(s*a)-s*h*b from min_le_right _ _]
  have b0 : 0 ≤ lo := le_max_left _ _
  have b1 : x*(s*a)-s*h*b ≤ lo := le_max_right _ _
  have pos := mul_pos (show 0 < s*h by positivity) (show 0 < L by linarith)
  refine ⟨lo+e+x*e,h*e,⟨e,rfl,he,by linarith,by linarith⟩,
    ⟨e,rfl,he,by linarith,by linarith⟩,⟨e+s*a,by ring,by positivity,by linarith,by linarith⟩⟩

theorem fitCut {x h s u v : ℝ} (hh : 0 < h) (hs : 0 < s)
    
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1)
    (cert : ∀ a : ℝ, 0 ≤ a → 4*a^2 ≤ 3 → a ≤ v → 2*a^2 ≤ 1+u → Crit x h s a) (base : 2*s*h < 1) (vert : 3*s^2 < 4) : StrictFit x h u v s := by
  by_cases h0 : (1-u)^2+v^2 ≤ 1
  · have ok : Triangle 1 u v :=
      ⟨le_rfl, by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v], hv, hd, h0⟩
    obtain ⟨X,Y,i,j,k⟩ := placeCut hh hs ok (cert v hv (altitude ok).1 le_rfl (by nlinarith)) base vert
    refine ⟨1,0,X,Y,by norm_num,i,?_,?_⟩
    · simpa using j
    · simpa using k
  · let L := √((1-u)^2+v^2)
    have eq : L^2 = (1-u)^2+v^2 := Real.sq_sqrt (by positivity)
    have hL : 1 ≤ L := by nlinarith [show 0 ≤ L from Real.sqrt_nonneg _]
    have pos : 0 < L := by linarith
    let b := (1-u)/L
    let a := v/L
    have hb : 0 ≤ b := div_nonneg (by nlinarith [sq_nonneg v]) pos.le
    have hb' : b ≤ L := (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg v])
    have ha : 0 ≤ a := div_nonneg hv pos.le
    have rot : b^2+a^2 = 1 := by unfold b a; field_simp; linarith
    have other : (L-b)^2+a^2 ≤ 1 := by
      have g : b*L=1-u := div_mul_cancel₀ _ pos.ne'
      nlinarith
    have ok : Triangle L b a := ⟨hL,hb,hb',ha,rot.le,other⟩
    have av : a ≤ v := by
      unfold a
      exact (div_le_iff₀ pos).mpr (by nlinarith)
    have small : 2*a^2 ≤ 1+u := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
      have az : a*L = v := div_mul_cancel₀ _ pos.ne'
      have ku : u ≤ 1 := by nlinarith [sq_nonneg v]
      rw [mul_assoc, ← mul_pow,az,eq]
      linarith only [mul_nonneg (sub_nonneg.mpr ku) (sub_nonneg.mpr hd)]
    obtain ⟨X,Y,i,j,k⟩ := placeCut hh hs ok (cert a ha (altitude ok).1 av small) base vert
    have e : b+(-b*u - -a*v) = L := by unfold b a; field_simp; linarith
    have f : a+(-a*u + -b*v) = 0 := by unfold b a; field_simp; ring
    refine ⟨-b,-a,X+s*h*b,Y+s*h*a,by nlinarith,k,?_,?_⟩
    · simpa only [mul_neg,add_neg_cancel_right] using i
    · rw [add_assoc, ← mul_add, e, add_assoc Y, ← mul_add, f, mul_zero, add_zero]
      exact j


theorem critBound {x h u v : ℝ} (hh : 0 < h) (bound : h ≤ 1/4)
    (left : x^2+h^2 ≤ 1) (right : (1-x)^2+h^2 ≤ 1)
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1)
    (easy : (7/100 ≤ x ∧ x ≤ 93/100) ∨ u ≤ 35/100 ∨ v ≤ 822/1000) :
    StrictFit x h u v (213/200) := by
  apply fitCut hh (by norm_num) hv hd _ (by linarith) (by norm_num)
  intro a pa ha av au k z side hz
  have ca : a ≤ 8661/10000 := by nlinarith
  rcases easy with mid|lo
  · have ck : k ≤ 93/100 := by rcases side with rfl|rfl <;> linarith
    have tz : z ≤ 2-1732/1000*a := by
      nlinarith [sq_nonneg (z-1/2),sq_nonneg (a-866/1000)]
    linarith only [mul_le_mul_of_nonneg_left tz hh.le, mul_le_mul_of_nonneg_right ck pa,
      mul_nonneg (sub_nonneg.mpr ca) (show 0 ≤ 93/100 - 1732/1000*h by linarith),bound]
  · have aa : a ≤ 822/1000 := by rcases lo with lo|lo <;> nlinarith
    have ck : k^2+h^2 ≤ 1 := by rcases side with rfl|rfl <;> assumption
    have hk : k ≤ 9683/10000 + 258/1000*(1/4-h) := by
      nlinarith [sq_nonneg (k-9683/10000), sq_nonneg (h-9683/10000*(258/1000))]
    have tz : z ≤ 57/100 + 144/100*(822/1000-a) := by
      nlinarith [sq_nonneg (z-57/100),sq_nonneg (a-57/100*(144/100))]
    linarith only [mul_le_mul_of_nonneg_left tz hh.le, mul_le_mul_of_nonneg_right hk pa,
      mul_nonneg (sub_nonneg.mpr aa) (show 0 ≤ 9683/10000 + 258/1000*(1/4-h) - 144/100*h by linarith),
      bound]
end Passage
