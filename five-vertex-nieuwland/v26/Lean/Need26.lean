import Need26Compare
/-! One centered crossing and three off-center crossings force a
change of views. Each solid may use its own arbitrary translation. -/
noncomputable section
namespace Five.Need26
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 29000
variable {h ε s : ℝ}

private lemma strict {r x y : ℝ} (p : 0<h) (q : 0<y) (u : 1<r)
    (e : r*(h*x)≤h*y) : x<y := by
  by_contra! n
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n p.le) (zero_lt_one.trans u).le
  linarith only [e,k,mul_lt_mul_of_pos_right u (mul_pos p q)]

theorem limit (p : 0<h) (k : h^2≤3/4) (e : 0<ε) (l : ε<1)
    (f : fixed h ε s) : s*(1-ε)≤1 := by
  by_contra! t
  have big : 1<s := by nlinarith only [t,e,l,mul_pos e (sub_pos.mpr l)]
  have ps := zero_lt_one.trans big
  obtain ⟨A,B,C,D,ab,cd,g,r⟩ := f
  obtain ⟨n,w,y⟩ := Center23.perp (A 0) (B 0)
  let u := axis A B n
  let v := axis C D n
  have z : u 0=0 := by simpa [u,axis] using y
  have unit : |u 1|^2 + |u 2|^2 = 1 := by
    have a : ⟪u,u⟫=1 := Center23.normal ab w
    rw [Shadow9.dot,z] at a
    rw [sq_abs,sq_abs];linarith only [a]
  have other : flat v^2+|v 2|^2=1 := by
    have a : ⟪v,v⟫=1 := Center23.normal cd w
    rw [Shadow9.dot] at a
    rw [flat,Real.sq_sqrt (by positivity),sq_abs];linarith only [a]
  have high : 0<max |u 1| |u 2| := by
    by_contra! bad
    rw [max_le_iff] at bad
    rw [le_antisymm bad.1 (abs_nonneg _),le_antisymm bad.2 (abs_nonneg _)] at unit
    norm_num at unit
  have sum : 0 < |u 1| + |u 2| :=
    high.trans_le (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  apply conflict (show 0≤flat v by unfold flat;positivity) (abs_nonneg (v 2)) (other.trans unit.symm)
  · obtain ⟨i,j,low⟩ := center_moving p k v
    exact strict p high big ((mul_le_mul_of_nonneg_left low ps.le).trans
      (test g n (center_host p z) i j))
  obtain ⟨i,j,b,low⟩ := outer_moving p k e l v
  apply strict p sum t
  have m := (mul_le_mul_of_nonneg_left low ps.le).trans (test (r i) n (outer_host p e l z i) j b)
  convert m using 1
  ring

/-- For every prescribed scale greater than one, four members of a
single family suffice to prevent uniform use of one pair of frames. -/
theorem obstruction (p : 0<h) (k : h^2≤3/4) (u : 1<s) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ¬fixed h ε s := by
  have ps := zero_lt_one.trans u
  let ε := (s-1)/(2*s)
  have a : 0<ε := div_pos (sub_pos.mpr u) (by positivity)
  have b : ε<1 := (div_lt_iff₀ (by positivity : 0<2*s)).mpr (by linarith)
  refine ⟨ε,a,b,?_⟩
  intro g
  have j : ε*(2*s)=s-1 := div_mul_cancel₀ _ (by positivity)
  linarith only [limit p k a b g,j,u]

theorem sharp (f : fixed (433/500) (1/256) s) : s≤256/255 := by
  have k := limit (by norm_num) (by norm_num) (by norm_num) (by norm_num) f
  linarith

theorem cannot : ¬fixed (433/500) (1/256) Origin.scale := by
  intro g
  linarith only [sharp g,Origin.scale_interval.1]

#print axioms limit
#print axioms obstruction
#print axioms sharp
#print axioms cannot
end Five.Need26
