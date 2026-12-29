import RadialBoxMetric

/-! Test nine distances under arbitrary common rescaling, with no
constraint on the pole distance. The multiplier may depend on the
point in the box. The pairwise inequalities eliminate it exactly. -/
namespace Five.RadialBox
open Box7 Box7.Pack Cells Tetra FourVertex Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

abbrev Index := Fin 3 × Fin 3

def first (i : Index) : Vertex :=
  if i.1 = 0 then ![1,2,2] i.2 else if i.1 = 1 then 3 else 4

def second (i : Index) : Vertex :=
  if i.1 = 0 then ![0,0,1] i.2 else i.2.castSucc.castSucc

def target (i : Index) : ℚ :=
  if i.1 = 0 then 18 else 6+3*(1.5805414679065:ℚ)^2

def tolerance : ℚ := 0.00200076999

/-- Radius allowance for an edge in a block. An edge of length d
changes by at most 1.74/n. Use 2d ≤ 1+d² to avoid a square root. -/
def widen (n : ℕ) (a : Span) : Span :=
  let b : ℚ := 1.74/n
  let e := b*(1+a.hi+b)
  ⟨a.lo-e,a.hi+e⟩

def ranges (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) (i : Index) : Span :=
  widen n (distance2 n B (σ (first i)) (σ (second i)))

def compatible (A : Index → Span) : Prop :=
  (∀ i, 0 < (A i).lo) ∧ ∀ i j, i ≠ j →
    (target i - tolerance)*(A j).hi ≤ (target j + tolerance)*(A i).lo

instance (A : Index → Span) : Decidable (compatible A) := by unfold compatible; infer_instance

def test (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) : Prop :=
  compatible (ranges n B σ)

instance (n : ℕ) (B : Box) (σ : Equiv.Perm Vertex) : Decidable (test n B σ) := by
  unfold test
  infer_instance

noncomputable section

/-- Pairwise interval intersection at a prescribed error. -/
theorem intersection {ι : Type} [Fintype ι] [Nonempty ι] {d t : ι → ℝ} {w : ℝ}
    (pw : 0 ≤ w) (pt : ∀ i, w < t i) (pd : ∀ i, 0 < d i) :
    (∃ r : ℝ, 0 < r ∧ ∀ i, |r*d i-t i| ≤ w) ↔
      ∀ i j, i ≠ j → (t i-w)*d j ≤ (t j+w)*d i := by
  constructor
  · rintro ⟨r,_,h⟩ i j _
    have a : (t i-w)/d i ≤ r := (div_le_iff₀ (pd i)).mpr (by linarith only [abs_le.mp (h i)])
    have b : r ≤ (t j+w)/d j := (le_div_iff₀ (pd j)).mpr (by linarith only [abs_le.mp (h j)])
    exact (div_le_div_iff₀ (pd i) (pd j)).mp (a.trans b)
  · intro h
    obtain ⟨k,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun i => (t i-w)/d i)
      Finset.univ_nonempty
    refine ⟨(t k-w)/d k,div_pos (sub_pos.mpr (pt k)) (pd k),fun i => ?_⟩
    have a := (div_le_iff₀ (pd i)).mp (maximal i (Finset.mem_univ i))
    have b : (t k-w)/d k ≤ (t i+w)/d i := by
      by_cases e : k = i
      · rw [e]
        exact div_le_div_of_nonneg_right (by linarith only [pw]) (pd i).le
      exact (div_le_div_iff₀ (pd k) (pd i)).mpr (h k i e)
    rw [abs_le]
    constructor <;> linarith only [a,(le_div_iff₀ (pd i)).mp b]

private lemma target_pos (i : Index) : (tolerance:ℝ) < target i := by
  unfold target
  split_ifs <;> norm_num [tolerance]

theorem common {A : Index → Span} (ok : compatible A) {d : Index → ℝ}
    (e : ∀ i, ((A i).lo:ℝ) ≤ d i ∧ d i ≤ ((A i).hi:ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, |r*d i-(target i:ℝ)| ≤ tolerance := by
  have p : 0 ≤ (tolerance:ℝ) := by norm_num [tolerance]
  have dp : ∀ i, 0 < d i := fun i =>
    lt_of_lt_of_le (by exact_mod_cast ok.1 i : (0:ℝ) < (A i).lo) (e i).1
  apply (intersection p target_pos dp).mpr
  intro i j ne
  have k : ((target i:ℝ)-tolerance)*(A j).hi ≤ ((target j:ℝ)+tolerance)*(A i).lo := by
    exact_mod_cast ok.2 i j ne
  exact (mul_le_mul_of_nonneg_left (e j).2 (sub_nonneg.mpr (target_pos i).le)).trans
    (k.trans (mul_le_mul_of_nonneg_left (e i).1 (add_nonneg (p.trans (target_pos j).le) p)))

private lemma target_error :
    |((6+3*(1.5805414679065:ℚ)^2:ℚ):ℝ) - (6+3*theta^2)| ≤ 0.00000000001 := by
  obtain ⟨a,b⟩ := Origin.verified.height
  norm_num [abs_le]
  constructor <;> nlinarith only [a,b]

def measured (P : Solid) (σ : Equiv.Perm Vertex) (i : Index) : ℝ :=
  dist (P (σ (first i))) (P (σ (second i)))^2

theorem classify {P : Solid} {σ : Equiv.Perm Vertex} {r : ℝ} (p : 0 < r)
    (h : ∀ i, |r*measured P σ i-(target i:ℝ)| ≤ tolerance) : rigid P := by
  let Q : Solid := fun i => (Real.sqrt r) • P (σ i)
  have rp := Real.sqrt_pos.mpr p
  have e (i : Index) : |dist (Q (first i)) (Q (second i))^2-(target i:ℝ)| ≤ tolerance := by
    rw [show Q = (fun i => Real.sqrt r • P (σ i)) from rfl]
    dsimp only
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt p.le]
    exact h i
  have base (i : Fin 3) :
      Window.Close (dist (Q (first (0,i))) (Q (second (0,i)))^2) 18 := by
    have b := e (0,i)
    norm_num only [target,ite_true,Rat.cast_ofNat,tolerance,Rat.cast_ofScientific] at b
    unfold Window.Close
    exact b.trans (by norm_num)
  have mixed (j i : Fin 3) (u : j ≠ 0) :
      Window.Close (dist (Q (first (j,i))) (Q (second (j,i)))^2) (6+3*theta^2) := by
    have b := e (j,i)
    simp only [target,u,ite_false] at b
    apply (abs_sub_le _ _ _).trans ((add_le_add b target_error).trans (by norm_num [tolerance]))
  have w : Window.NineBounds Q theta :=
    ⟨base 0,base 1,base 2,fun i => mixed 1 i (by decide),fun i => mixed 2 i (by decide)⟩
  have eq : number (hull Q) = number (hull (P ∘ σ)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (P ∘ σ)
  rw [Meter.reindex P σ] at eq
  exact ⟨(Window.distance _ w).1.trans_eq eq,fun low =>
    pull P _ rp (AffineIsometryEquiv.refl ℝ Space) σ (Window.rigidity _ w (eq.trans_le low)).1⟩

private lemma widened_has {n : ℕ} {a : Span} {x y : ℝ}
    (l : (a.lo:ℝ) ≤ x^2) (u : x^2 ≤ (a.hi:ℝ))
    (px : 0 ≤ x) (py : 0 ≤ y) (h : |x-y| ≤ 1.74/(n:ℝ)) :
    ((widen n a).lo:ℝ) ≤ y^2 ∧ y^2 ≤ ((widen n a).hi:ℝ) := by
  have sum : x+y ≤ 1+(a.hi:ℝ)+1.74/(n:ℝ) := by
    linarith only [sq_nonneg (x-1),abs_le.mp h,u]
  have sq : |x^2-y^2| ≤ 1.74/(n:ℝ)*(1+(a.hi:ℝ)+1.74/(n:ℝ)) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg px py),mul_comm]
    exact mul_le_mul h sum (add_nonneg px py) (by positivity)
  simp only [widen]
  push_cast
  constructor <;> linarith only [abs_le.mp sq,l,u]

theorem sound_any {n : ℕ} {B : Box} {σ : Equiv.Perm Vertex} {q : Node} {P : Solid}
    (h : InBox q B) (ok : test n B σ)
    (d : dist (geom (grid n q)) P < 0.87/(n:ℝ)) : rigid P := by
  have env (i : Index) :
      ((ranges n B σ i).lo:ℝ) ≤ measured P σ i ∧
      measured P σ i ≤ ((ranges n B σ i).hi:ℝ) := by
    let X := geom (grid n q)
    let a := σ (first i)
    let b := σ (second i)
    have l := distance2_has n h a b
    have lo : (((distance2 n B a b).lo):ℝ) ≤ dist (X a) (X b)^2 := by
      rw [← RatLocal.d2_eq]
      exact_mod_cast l.1
    have hi : dist (X a) (X b)^2 ≤ ((distance2 n B a b).hi:ℝ) := by
      rw [← RatLocal.d2_eq]
      exact_mod_cast l.2
    have m : |dist (X a) (X b) - dist (P a) (P b)| ≤ 1.74/(n:ℝ) := by
      have e (k : Vertex) : dist (X k) (P k) < 0.87/(n:ℝ) :=
        (dist_le_pi_dist _ _ k).trans_lt d
      have t := dist_triangle (X a) (P a) (P b)
      have v := dist_triangle (P a) (X a) (X b)
      have u := dist_triangle (P a) (X b) (P b)
      have w := dist_triangle (X a) (P b) (X b)
      rw [dist_comm (P a) (X a)] at v
      rw [dist_comm (P b) (X b)] at w
      rw [abs_le,show (1.74:ℝ)/n = 0.87/n+0.87/n by ring]
      constructor <;> linarith only [t,v,u,w,e a,e b]
    exact widened_has lo hi dist_nonneg dist_nonneg m
  obtain ⟨r,p,k⟩ := common ok env
  exact classify p k

theorem sound {n : ℕ} {B : Box} {σ : Equiv.Perm Vertex} {q : Node} {P : Solid}
    (_hn : 1000000000000 ≤ n) (h : InBox q B) (ok : test n B σ)
    (d : dist (geom (grid n q)) P < 0.87/(n:ℝ)) : rigid P := sound_any h ok d

#print axioms intersection
#print axioms sound
end
end Five.RadialBox
