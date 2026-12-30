import Offset14
/-! An offset example where changing the host rescues both poles.
The incorrect fixed choice fails even at unit scale. -/
noncomputable section
namespace Five.Offset14.Test
open Tetra FourVertex Tetra.Expansion
open Ana12 (A B T model)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5700000
set_option maxRecDepth 30000

def h : ℝ := 1.11761
def b : ℝ := 1.117612
def Q := form 0 0.05 h 0 0.05 b
def L : ℝ := 0.639+r*0.05
def f : Plane →ₗ[ℝ] ℝ :=
  (-b) • LinearMap.fst ℝ ℝ ℝ + L • LinearMap.snd ℝ ℝ ℝ
lemma val (x : Plane) : f x = -b*x.1+L*x.2 := rfl

lemma bounds {x : Plane} (p : x ∈ panel Q (lens w r) Shape13.zrow) :
    -(b*r) ≤ f x ∧ f x ≤ b*0.639 := by
  have sub : panel Q (lens w r) Shape13.zrow ⊆
      {y : Plane | -(b*r) ≤ f y} ∩ {y : Plane | f y ≤ b*0.639} := by
    apply convexHull_min _
      ((convex_halfSpace_ge f.isLinear _).inter (convex_halfSpace_le f.isLinear _))
    rintro _ ⟨i,rfl⟩
    change -(b*r) ≤ f (shot (lens w r) Shape13.zrow (Q i)) ∧ f (shot (lens w r) Shape13.zrow (Q i)) ≤ b*0.639
    have t : T ≤ 1.73205081 := by apply Real.sqrt_le_iff.mpr;norm_num
    fin_cases i <;> rw [val] <;>
      norm_num [Q,form,model,A,B,Ana12.C,b,h,r,L,shot,lens,w,Five.triple,Shape13.zrow]
    all_goals split_ands <;> linarith only [Ana12.tlo,t]
  exact sub p

def image (l : ℝ) (i : Vertex) :=
  shot (flat h 0.05) (rise h 0 0.05 l) (Q i)
lemma excess (i : Vertex) (l : ℝ) (ok : (l=1 ∧ i=1) ∨ (l= -1 ∧ i=0)) :
    b*(r+0.639) < f (image l i)-f (image l 2) := by
  have p : 0<W h 0.05 := by unfold W;positivity
  have u : W h 0.05 ≤ 1.5335 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [h]
  have k : 1.093 < 1.5*h/W h 0.05 := by
    rw [lt_div_iff₀ p]
    unfold h at u ⊢;linarith
  have z : b*(r+0.639) < b*(1.5*h/W h 0.05)+L*T/2 := by
    unfold L b r;linarith only [k,Ana12.tlo]
  have eq : f (image l i)-f (image l 2)=b*(1.5*h/W h 0.05)+L*T/2 := by
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [val,val] <;>
      simp [image,shot,flat,rise,Q,form,model,A,B,Ana12.C,Five.triple] <;> ring
  rwa [eq]

theorem fixed {l k : ℝ} (sg : l^2=1) (big : 1 ≤ k) :
    ¬∃ t : Plane, ∀ i, k • image l i + t ∈ panel Q (lens w r) Shape13.zrow := by
  rintro ⟨t,z⟩
  obtain ⟨i,eq⟩ : ∃ i : Vertex, (l=1 ∧ i=1) ∨ (l= -1 ∧ i=0) := by
    rcases mul_eq_zero.mp (show (l-1)*(l+1)=0 by linarith) with p|p
    · exact ⟨1,Or.inl ⟨by linarith,rfl⟩⟩
    exact ⟨0,Or.inr ⟨by linarith,rfl⟩⟩
  have a := (bounds (z i)).2
  have d := (bounds (z 2)).1
  simp only [map_add,map_smul,smul_eq_mul] at a d
  have w0 := excess i l eq
  have le := mul_le_mul_of_nonneg_right big
    (le_trans (by norm_num [b,r] : (0:ℝ) ≤ b*(r+0.639)) w0.le)
  linarith only [le,a,d,w0]

theorem adaptive :
    ∃ d e l, level d e ∧ l^2=1 ∧ ∃ t : Plane,
      ∀ i, s • image l i + t ∈ panel Q (lens d e) Shape13.zrow := by
  have g : Data 0 0.05 0 0.05 h b 0.05 := by
    constructor <;> norm_num [h,b,Room]
  obtain ⟨d,e,o,m⟩ := host g.large g.px g.py g.norm g.next
  obtain ⟨l,sg,a,b0⟩ := pair g o m
  exact ⟨d,e,l,o,sg,delta h 0 0.05 l,fun i => (projected g o sg a b0 i).1⟩
#print axioms adaptive
#print axioms fixed
end Five.Offset14.Test
