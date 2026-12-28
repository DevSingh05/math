import DenseCore
import Least5
noncomputable section
namespace Five.Cells
open Tetra FourVertex Meter Passage5 Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

lemma strict_coord {x : E} (h : Strict x) (i : Fin 8) : |x i| < 1 := by
  have a (j : Vertex) (p : 1 < j) : (data x j 0)^2+(data x j 1)^2+(data x j 2)^2 < 1 := by
    have e := h.2.2.1 0 j p
    rw [Fin.sum_univ_three] at e
    have z (k : Fin 3) : data x 0 k = 0 := by fin_cases k <;> rfl
    simpa only [z,zero_sub,even_two.neg_pow] using e
  have b (j : Vertex) (p : 1 < j) (k : Fin 3) : |data x j k| < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 1)
    rw [sq_abs]
    have w := a j p
    have l := sq_nonneg (data x j 0)
    have m := sq_nonneg (data x j 1)
    have r := sq_nonneg (data x j 2)
    fin_cases k
    · change data x j 0 ^ 2 < _;linarith
    · change data x j 1 ^ 2 < _;linarith
    · change data x j 2 ^ 2 < _;linarith
  fin_cases i
  · exact b 2 (by decide) 0
  · exact b 2 (by decide) 1
  · exact b 3 (by decide) 0
  · exact b 3 (by decide) 1
  · exact b 3 (by decide) 2
  · exact b 4 (by decide) 0
  · exact b 4 (by decide) 1
  · exact b 4 (by decide) 2

def allowed (n : ℕ) (q : Fin 8 → ℤ) :=
  (∀ i, |q i| < (n:ℤ)) ∧ Strict (grid n q) ∧ Generic (grid n q)
def safe (n : ℕ) (s : ℝ) : Prop :=
  ∀ q, allowed n q → Extreme (geom (grid n q)) → s ≤ number (hull (geom (grid n q)))

theorem integer_obstruction {s : ℝ} (lim : s ≤ 1.0073) {P : Solid} (f : Full P)
    (bad : number (hull P) < s) :
    ∀ᶠ n : ℕ in atTop, ∃ q, allowed n q ∧ number (hull (geom (grid n q))) < s := by
  obtain ⟨y,j,k,g⟩ := interior_bad lim f bad
  have o := (Five.Bracket.below_open (s:=s)).preimage geom_cont
  have near := grid_near (good.1.inter (strict_open.inter o))
    (x:=y) ⟨j,k,genuine j,g⟩
  filter_upwards [near,eventually_gt_atTop 0] with n hn pos
  obtain ⟨q,w,h,_,l⟩ := hn
  refine ⟨q,⟨?_,h,w⟩,l⟩
  intro i
  have p : 0 < (n:ℝ) := by exact_mod_cast pos
  have u := strict_coord h i
  rw [grid,abs_div,abs_of_pos p,div_lt_iff₀ p,one_mul] at u
  exact_mod_cast u

/-- A smaller example forces failure on EVERY sufficiently fine integer
mesh, including only generic shapes with the two end vertices fixed. -/
theorem global_equivalence {s : ℝ} (lim : s ≤ 1.0073) :
    (∀ P : Solid, Full P → s ≤ number (hull P)) ↔ ∃ᶠ n : ℕ in atTop, safe n s := by
  constructor
  · intro h
    exact (Eventually.of_forall fun n q g _ => h _ (genuine g.2.2)).frequently
  · intro h P f
    by_contra! bad
    have k := integer_obstruction lim f bad
    obtain ⟨n,m,q,g,b⟩ := (h.and_eventually k).exists
    have a : 1.0073 < goal := by linarith only [PassageFive.gap]
    have e := TightBox.extreme_below (genuine g.2.2) (b.trans (lim.trans_lt a))
    exact not_lt_of_ge (m q g e) b

theorem target_grid : Target ↔ ∃ᶠ n : ℕ in atTop, safe n Origin.scale := by
  rw [target_iff_all]
  exact global_equivalence (below_cutoff.trans (cutoff_lt.trans (by norm_num))).le
#print axioms target_grid
#print axioms integer_obstruction
end Five.Cells
