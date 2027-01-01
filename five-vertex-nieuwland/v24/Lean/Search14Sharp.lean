import Search14Bridge
/-! A fixed signed plane pair has a different maximum at each of three
shapes. All six maxima here are exact, including boundary contact. -/
noncomputable section
namespace Five.Search14
open Tetra FourVertex Cells Box7 Box7.Pack Atlas Vertex13
set_option maxHeartbeats 7200000
set_option maxRecDepth 35000

lemma grid49 : profile 0.49=grid N Example.q := by
  funext i;fin_cases i <;> norm_num [profile,grid,N,Example.q]

theorem up49 : IsGreatest (scores 0.49 true) (Example.upMax:ℝ) :=
  chart (v:=Example.host) (a:=Example.up) (by norm_num) grid49
    (by decide +kernel) (by decide +kernel) Example.upFit Example.upUpper
#print axioms up49

theorem down49 : IsGreatest (scores 0.49 false) (Example.downMax:ℝ) :=
  chart (v:=Example.host) (a:=Example.down) (by norm_num) grid49
    (by decide +kernel) (by decide +kernel) Example.downFit Example.downUpper
#print axioms down49

lemma grid50 : profile 0.50=grid N Side50.q := by
  funext i;fin_cases i <;> norm_num [profile,grid,N,Side50.q]

theorem up50 : IsGreatest (scores 0.50 true) (Side50.upMax:ℝ) :=
  chart (v:=Side50.host) (a:=Side50.up) (by norm_num) grid50
    (by decide +kernel) (by decide +kernel) Side50.upFit Side50.upUpper
#print axioms up50

theorem down50 : IsGreatest (scores 0.50 false) (Side50.downMax:ℝ) :=
  chart (v:=Side50.host) (a:=Side50.down) (by norm_num) grid50
    (by decide +kernel) (by decide +kernel) Side50.downFit Side50.downUpper
#print axioms down50

lemma grid51 : profile 0.51=grid N Side51.q := by
  funext i;fin_cases i <;> norm_num [profile,grid,N,Side51.q]

theorem up51 : IsGreatest (scores 0.51 true) (Side51.upMax:ℝ) :=
  chart (v:=Side51.host) (a:=Side51.up) (by norm_num) grid51
    (by decide +kernel) (by decide +kernel) Side51.upFit Side51.upUpper
#print axioms up51

theorem down51 : IsGreatest (scores 0.51 false) (Side51.downMax:ℝ) :=
  chart (v:=Side51.host) (a:=Side51.down) (by norm_num) grid51
    (by decide +kernel) (by decide +kernel) Side51.downFit Side51.downUpper
#print axioms down51
lemma too_large {d : ℚ} {c : ℝ} {t : ℝ} {b : Bool}
    (g : IsGreatest (scores t b) (d:ℝ)) (h : (d:ℝ)<c^2) :
    ¬ ∃ s ∈ scores t b, c^2 ≤ s := by
  rintro ⟨s,w,k⟩
  exact h.not_ge (k.trans (g.2 w))

theorem switches :
    (∃ s ∈ scores 0.49 true, 1.00726^2 ≤ s) ∧
    (¬ ∃ s ∈ scores 0.49 false, 1^2 ≤ s) ∧
    (∃ s ∈ scores 0.51 false, 1.0119^2 ≤ s) ∧
    (¬ ∃ s ∈ scores 0.51 true, 1^2 ≤ s) ∧
    (¬reaches 0.50 1.004) := by
  refine ⟨⟨_,up49.1,by norm_num [Example.upMax]⟩,
    too_large down49 (by norm_num [Example.downMax]),
    ⟨_,down51.1,by norm_num [Side51.downMax]⟩,
    too_large up51 (by norm_num [Side51.upMax]),?_⟩
  rintro ⟨b,s,w,l⟩
  cases b
  · exact too_large down50 (c:=1.004) (by norm_num [Side50.downMax]) ⟨s,w,l⟩
  exact too_large up50 (c:=1.004) (by norm_num [Side50.upMax]) ⟨s,w,l⟩

theorem gap {r : ℝ} (a : 1.004 ≤ r) (b : r ≤ 1.00726) :
    reaches 0.49 r ∧ reaches 0.51 r ∧ ¬reaches 0.50 r := by
  obtain ⟨⟨k,w,h⟩,_,⟨s,p,v⟩,_,bad⟩ := switches
  refine ⟨⟨true,k,w,(pow_le_pow_left₀ (by linarith) b 2).trans h⟩,
    ⟨false,s,p,(pow_le_pow_left₀ (by linarith) (by linarith : r ≤ 1.0119) 2).trans v⟩,?_⟩
  rintro ⟨i,l,j,t⟩
  exact bad ⟨i,l,j,(pow_le_pow_left₀ (by norm_num) a 2).trans t⟩

theorem nonconvex {r : ℝ} (a : 1.004 ≤ r) (b : r ≤ 1.00726) :
    ¬ Convex ℝ {t : ℝ | reaches t r} := by
  intro g
  obtain ⟨m,n,h⟩ := gap a b
  have bad := g (x:=0.49) (y:=0.51) m n (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,show (1:ℝ)/2*0.49+1/2*0.51=0.50 by norm_num] at bad
  exact h bad
#print axioms switches
#print axioms gap
#print axioms nonconvex
end Five.Search14
