import SpikeRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def mix (u a b c : ℝ) : ℝ := (1-u)^2*a + 2*u*(1-u)*b + u^2*c
def vval (r : Vec) (u : ℝ) : ℝ := mix u r.x r.y r.z
def eval (g : Grid) (x y : ℝ) : ℝ := mix x (vval g.x y) (vval g.y y) (vval g.z y)

theorem mix_ok {x a b c : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ mix x a b c := by
  have : 0 ≤ 1-x := sub_nonneg.mpr x1
  unfold mix
  positivity

theorem vec_ok (r : Vec) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (h : Vec.ok r = true) : 0 ≤ vval r x := by
  simp [Vec.ok] at h
  apply mix_ok x0 x1
  · exact_mod_cast h.1.1
  · exact_mod_cast h.1.2
  · exact_mod_cast h.2

theorem grid_ok (g : Grid) (x y : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : Grid.ok g = true) : 0 ≤ eval g x y := by
  simp only [Grid.ok,Bool.and_eq_true] at h
  exact mix_ok x0 x1 (vec_ok _ _ y0 y1 h.1.1)
     (vec_ok _ _ y0 y1 h.1.2) (vec_ok _ _ y0 y1 h.2)

theorem transpose (f : Vec → Vec) (g : Grid) (x y : ℝ) :
    eval (turn f g) y x =
      mix x (vval (f g.x) y) (vval (f g.y) y) (vval (f g.z) y) := by
  simp only [turn,eval,vval,mix]
  ring

def half (hi : Bool) (y : ℝ) := if hi then (1+y)/2 else y/2
theorem split1 (hi : Bool) (v : Vec) (y : ℝ) :
    vval (Vec.split hi v) y = 4*vval v (half hi y) := by
  cases hi <;> simp [vval,Vec.split,half,mix] <;> ring

theorem split2 (hi : Bool) (g : Grid) (x y : ℝ) :
    eval (turn (Vec.split hi) g) y x = 4*eval g x (half hi y) := by
  rw [transpose]
  simp only [split1,eval,mix]
  ring

def criterion (a b c : ℝ) := 0 ≤ c ∨ 0 ≤ a ∧ 0 ≤ b
def safe (c : Check) (x y : ℝ) :=
  criterion (eval c.x x y) (eval c.y x y) (eval c.z x y)
theorem covered (c : Check) (x y : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : accepts c = true) : safe c x y := by
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h | ⟨ha,hb⟩
  · exact Or.inl (grid_ok _ _ _ x0 x1 y0 y1 h)
  · exact Or.inr ⟨grid_ok _ _ _ x0 x1 y0 y1 ha,grid_ok _ _ _ x0 x1 y0 y1 hb⟩

theorem parent (hi : Bool) (c : Check) (x y : ℝ) (h : safe (Check.split hi c) y x) :
    safe c x (half hi y) := by
  simp only [safe,criterion,Check.split,Tri.fmap,split2] at h
  unfold safe criterion
  rcases h with h | ⟨ha,hb⟩
  · left; linarith
  · right; constructor <;> linarith

theorem verifier_sound (n : Nat) (c : Check) (x y : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : verify n c = true) : safe c x y := by
  induction n generalizing c x y with
  | zero => exact covered c x y x0 x1 y0 y1 h
  | succ n ih =>
    simp only [verify,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨hl,hr⟩
    · exact covered c x y x0 x1 y0 y1 h
    by_cases l : y ≤ 1/2
    · have p := parent false c x (2*y)
         (ih _ _ _ (by linarith) (by linarith) x0 x1 hl)
      rwa [show half false (2*y)=y from by simp [half]] at p
    · have p := parent true c x (2*y-1)
         (ih _ _ _ (by linarith) (by linarith) x0 x1 hr)
      rwa [show half true (2*y-1)=y from by simp [half]] at p


end Tetra.Spike
