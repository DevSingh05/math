import Hinge23
/-! The optimum cost at fixed pole mass is the maximum of four affine
functions of that mass. A finite formula selects the least feasible
mass if any exists. -/
noncomputable section
namespace Five.Hinge23
open Tetra FourVertex Real
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000
variable {A B C : Data} {p q d h t : ℝ}

def threshold (a b : ℝ) : ℝ := if 0<b then a/b else 0

def least (A B C : Data) (p q d h : ℝ) :=
  max 0 (max (threshold (peak A+peak B+peak C-h) (d-h))
    (max (threshold (peak A+adjust A B p+peak C-h) (d-p*d-h))
      (max (threshold (peak A+peak B+adjust A C q-h) (d-q*d-h))
           (threshold (peak A+adjust A B p+adjust A C q-h) (d-p*d-q*d-h)))))

def valid (A B C : Data) (p q d h t : ℝ) :=
  0≤t ∧ t≤1 ∧ envelope A B C p q (d*t) ≤ h*(1-t)

lemma lines :
    envelope A B C p q (d*t) ≤ h*(1-t) ↔
    peak A+peak B+peak C-h ≤ (d-h)*t ∧
    peak A+adjust A B p+peak C-h ≤ (d-p*d-h)*t ∧
    peak A+peak B+adjust A C q-h ≤ (d-q*d-h)*t ∧
    peak A+adjust A B p+adjust A C q-h ≤ (d-p*d-q*d-h)*t := by
  simp only [envelope,add_max,max_add,max_le_iff]
  constructor <;> intro g <;> split_ands <;> linarith only [g]

lemma thresh {a b : ℝ} (pt : 0≤t) (e : a≤b*t) : threshold a b≤t := by
  unfold threshold;split
  · exact (div_le_iff₀ (by assumption)).mpr (by rwa [mul_comm])
  exact pt

lemma active {a b z : ℝ} (e : a≤b*t) (l : z≤t) (m : threshold a b≤z) :
    a≤b*z := by
  unfold threshold at m
  split at m
  · rw [mul_comm];exact (div_le_iff₀ (by assumption)).mp m
  exact e.trans (mul_le_mul_of_nonpos_left l (le_of_not_gt (by assumption)))

theorem minimal (v : valid A B C p q d h t) :
    valid A B C p q d h (least A B C p q d h) ∧ least A B C p q d h ≤ t := by
  obtain ⟨s,u,e⟩ := v
  obtain ⟨a,b,c,f⟩ := lines.mp e
  have l : least A B C p q d h ≤ t :=
    max_le s (max_le (thresh s a) (max_le (thresh s b) (max_le (thresh s c) (thresh s f))))
  refine ⟨⟨le_max_left _ _,l.trans u,lines.mpr ?_⟩,l⟩
  refine ⟨active a l ?_,active b l ?_,active c l ?_,active f l ?_⟩
  all_goals unfold least; simp [le_max_iff]

theorem decision (hd : 0≤d) (hp : 0≤p) (hq : 0≤q) (sum : p+q=1) :
    (∃ u : ℝ, 0≤u ∧ u≤1 ∧ ∃ w, legal (d*u) w ∧ charge A B C p q w ≤ h*(1-u)) ↔
        valid A B C p q d h (least A B C p q d h) := by
  constructor
  · rintro ⟨u,a,b,k⟩
    exact (minimal (A:=A) (B:=B) (C:=C) (p:=p) (q:=q) (d:=d) (h:=h) (t:=u)
      ⟨a,b,(Hinge23.exact A B C hp hq sum (mul_nonneg hd a)).mp k⟩).1
  rintro ⟨a,b,k⟩
  exact ⟨_,a,b,(Hinge23.exact A B C hp hq sum (mul_nonneg hd a)).mpr k⟩
#print axioms minimal
#print axioms decision
end Five.Hinge23
