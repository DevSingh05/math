import RightFrame
import SharpRightDefs

/-! A local projection argument for tetrahedra near the equilateral-base
spike. The source and target orderings can be chosen independently. -/
noncomputable section
namespace SharpRight
open Real Tetra
set_option maxHeartbeats 2000000

/-- In each ordering the apex occupies slot 3. The source order is i,j,l,F.
The target order is o,p,q,F, with the first spoke oF of length one. -/
def dataOf (e : Edges) (σ τ : Equiv.Perm I) : Data :=
  ⟨e (σ 0) (σ 3), e (σ 1) (σ 3), e (σ 2) (σ 3),
   e (σ 0) (σ 1), e (σ 0) (σ 2), e (σ 1) (σ 2),
   e (τ 1) (τ 3), e (τ 0) (τ 1)⟩

/-- The Gram matrix of the three source spokes. -/
theorem source_frame {e : Edges} {d : Data} (rd : RegularData e)
    (t : d.t = e 0 3) (r : d.r = e 1 3) (v : d.v = e 2 3)
    (h : d.h = e 0 1) (k : d.k = e 0 2) (n : d.n = e 1 2)
    (ht : 0 < d.t) (hl : 0 < d.L) (hz : 0 < d.Z) :
    View e ![√d.t,d.z/√d.t,d.P,0] ![0,d.L,d.Q,0] ![0,0,d.Z,0] := by
  have rt : (√d.t)^2=d.t := Real.sq_sqrt ht.le
  have rs : 0 < √d.t := Real.sqrt_pos_of_pos ht
  have l2 : d.L^2 = d.h-((d.t-d.r+d.h)/2)^2/d.t :=
    Real.sq_sqrt (Real.sqrt_pos.mp hl).le
  have z2 : d.Z^2 = d.k-((d.t-d.v+d.k)/2)^2/d.t-d.Q^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hz).le
  apply frame rd (rt.trans t)
  · rw [div_pow,rt,l2,← r]
    unfold Data.z
    field_simp
    ring
  · rw [z2,← v]
    unfold Data.P
    rw [div_pow,mul_pow,rt]
    field_simp
    ring
  · rw [← t,← r,← h]
    unfold Data.z
    field_simp
  · rw [← t,← v,← k]
    unfold Data.P
    rw [mul_div_cancel₀ _ (by positivity : 2*√d.t ≠ 0)]
  · rw [← r,← v,← n]
    unfold Data.Q
    rw [mul_div_cancel₀ _ hl.ne']
    unfold Data.z Data.P
    rw [div_mul_div_comm,show √d.t*(2*√d.t)=2*d.t by linarith only [rt]]
    field_simp
    ring

/-- Orient the target face in the coordinate plane, with oF horizontal. -/
theorem target_frame {e : Edges} {d : Data} (ge : Tetra.Good e)
    (first : e 0 3 = 1) (R : d.R = e 1 3) (p : d.p = e 0 1) (hj : 0 < d.J) :
    ∃ X Y Z : ℝ, View e ![1,d.B/2,X,0] ![0,d.J/2,Y,0] ![0,0,Z,0] := by
  have j2 : d.J^2 = 4*d.p-(1-d.R+d.p)^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hj).le
  apply complete ge one_pos (by linarith) (by simpa using first.symm)
  · unfold Data.B
    linarith only [j2,R]
  · unfold Data.B
    linarith only [first,p,R]

/-- Rotate the source so that its first projected coordinate is proportional
to x - W y and its second projected coordinate is z. -/
theorem project {e : Edges} {u v w : Row} (raw : View e u v w)
    {W A : ℝ} (pa : 0 < A) (a2 : A^2 = 1 + W^2) :
    View e (fun i => (u i - W*v i)/A) w (fun i => (W*u i+v i)/A) := by
  intro i j
  rw [← raw i j]
  have eq := congrArg (fun t => t*((u i-u j)^2+(v i-v j)^2)) a2
  field_simp
  linarith only [eq]

theorem on_first (a b X Y c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Inside ![1,a,X,0] ![0,b,Y,0] c 0 := by
  refine ⟨![c,0,0,1-c],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [hc,sub_nonneg.mpr hc']
  all_goals simp [Fin.sum_univ_four]

theorem on_second (a b X Y c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Inside ![1,a,X,0] ![0,b,Y,0] (c*a) (c*b) := by
  refine ⟨![0,c,0,1-c],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [hc,sub_nonneg.mpr hc']
  all_goals simp [Fin.sum_univ_four]

theorem contact {d : Data} {W : ℝ} (ht : 0 < d.t) (hj : 0 < d.J)
    (hy : d.Y W = 0) :
    (d.P-W*d.Q)/√d.t = d.beta W * (d.B/2) ∧
    √(1+W^2)/√d.t * d.Z = d.beta W * (d.J/2) := by
  have rs : 0 < √d.t := Real.sqrt_pos_of_pos ht
  unfold Data.Y at hy
  have w : d.P-W*d.Q = d.Z*(d.B/d.J)*√(1+W^2) := by linarith only [hy]
  rw [w]
  unfold Data.beta
  constructor <;> field_simp

/-- Equality of the contact expression places the last source vertex on the
second target spoke. The other three land on the first spoke. -/
theorem containment {d : Data} {W : ℝ} (X Y : ℝ) (ht : 0 < d.t)
    (hj : 0 < d.J) (a0 : 0 ≤ d.alpha W) (a1 : d.alpha W ≤ 1)
    (b0 : 0 ≤ d.beta W) (b1 : d.beta W ≤ 1) (hy : d.Y W = 0) :
    ∀ i : I, Inside ![1,d.B/2,X,0] ![0,d.J/2,Y,0]
       (√(1+W^2)/√d.t *
         ((![√d.t,d.z/√d.t,d.P,0] i - W*![0,d.L,d.Q,0] i)/√(1+W^2)))
       (√(1+W^2)/√d.t * ![0,0,d.Z,0] i) := by
  have rs : 0 < √d.t := Real.sqrt_pos_of_pos ht
  have rw0 : 0 < √(1+W^2) := by positivity
  have cancel (x : ℝ) : √(1+W^2)/√d.t * (x/√(1+W^2)) = x/√d.t := by field_simp
  have j : (d.z/√d.t - W*d.L)/√d.t = d.alpha W := by
    unfold Data.alpha
    rw [sub_div,div_div,Real.mul_self_sqrt ht.le]
  intro i
  rw [cancel]
  fin_cases i
  · simpa [rs.ne'] using on_first (d.B/2) (d.J/2) X Y 1 (by norm_num) le_rfl
  · change Inside _ _ ((d.z/√d.t-W*d.L)/√d.t) (√(1+W^2)/√d.t * 0)
    rw [j,mul_zero]
    exact on_first _ _ _ _ _ a0 a1
  · obtain ⟨x,y⟩ := contact ht hj hy
    change Inside _ _ ((d.P-W*d.Q)/√d.t) (√(1+W^2)/√d.t * d.Z)
    rw [x,y]
    exact on_second _ _ _ _ _ b0 b1
  · simpa using on_first (d.B/2) (d.J/2) X Y 0 le_rfl (by norm_num)

theorem scale_compare {s t W : ℝ} {strict : Prop} (ht : 0 < t) (hs : 0 < s)
    (weak : s^2*t ≤ 1+W^2) (strong : strict → s^2*t < 1+W^2) :
    s ≤ √(1+W^2)/√t ∧ (strict → s < √(1+W^2)/√t) := by
  have rt := Real.sqrt_pos_of_pos ht
  have ps : 0 < s*√t := by positivity
  have pw : 0 < √(1+W^2) := by positivity
  constructor
  · rw [le_div_iff₀ rt,← sq_le_sq₀ ps.le pw.le,mul_pow,Real.sq_sqrt ht.le,
      Real.sq_sqrt (by positivity : 0 ≤ 1+W^2)]
    exact weak
  · intro h
    rw [lt_div_iff₀ rt,← sq_lt_sq₀ ps.le pw.le,mul_pow,Real.sq_sqrt ht.le,
      Real.sq_sqrt (by positivity : 0 ≤ 1+W^2)]
    exact strong h

/-- The algebraic witness gives a genuine fit, strict in scale whenever
the inequality for the root parameter is strict. -/
theorem fits {e : Edges} (ge : Tetra.Good e) (σ τ : Equiv.Perm I)
    (spoke : e (τ 0) (τ 3) = 1) {s : ℝ} {strict : Prop}
    (ok : Good s (dataOf e σ τ) strict) :
    ∃ S : ℝ, Fits e S ∧ s ≤ S ∧ (strict → s < S) := by
  let d := dataOf e σ τ
  have raw := source_frame (d:=d) (ge.perm σ).data rfl rfl rfl rfl rfl rfl
    ok.ts ok.ls ok.zs
  obtain ⟨X,Y,Z,host⟩ := target_frame (d:=d) (ge.perm τ) spoke rfl rfl ok.js
  obtain ⟨W,_,a0,a1,b0,b1,hy,weak,strong⟩ := ok.witness
  have norm : (√(1+W^2))^2 = 1+W^2 := Real.sq_sqrt (by positivity)
  have plug := project raw (by positivity) norm
  exact ⟨_,reorder_two host plug (containment X Y ok.ts ok.js a0 a1 b0 b1 hy),
    scale_compare ok.ts ok.ss weak strong⟩

#print axioms fits
end SharpRight
