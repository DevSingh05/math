import DiamondShift

/-! Rational support values and elimination of the common vertical
translation. The indices of the two host apices are 2 and k. Set k=0
to use only the upper triangle. -/
namespace Five.Diamond9
open Tetra Box7 Box7.Pack Atlas
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

structure View where
  p : ℚ
  q : ℚ
  a : ℚ
  b : ℚ
  e : ℚ
  k : Vertex

def view (p q d a b u e : ℤ) (k : Vertex) : View :=
  ⟨(p:ℚ)/d,(q:ℚ)/d,(a:ℚ)/u,(b:ℚ)/u,e,k⟩

def pole (v : View) (i : Bool) : Vertex :=
  if i ∧ v.k ≠ 0 then v.k else 2

def lo (B : Box) (j : Vertex) := gridQ N B.lo j
def hi (B : Box) (j : Vertex) := gridQ N B.hi j
def pair (v : View) (e : Pattern) : Pattern := fun i => if v.k=0 then e false else e i
def pick (B : Box) (v : View) (e : Pattern) (i : Bool) : ℚ :=
  if pair v e i then hi B (pole v i) 0 else lo B (pole v i) 0

def linear (B : Box) (f g : ℚ) (i : Vertex) : ℚ :=
  max (f * lo B i 1) (f * hi B i 1) + max (g * lo B i 2) (g * hi B i 2)

def support (B : Box) (f g : ℚ) : ℚ :=
  let z := linear B f g
  max (max (max (max (z 0) (z 1)) (z 2)) (z 3)) (z 4)

def peak (B : Box) (v : View) (i : Bool) : ℚ :=
  if i ∧ v.k ≠ 0 then linear B v.p v.q v.k
  else -linear B (-v.p) (-v.q) 2

def L (B : Box) (v : View) (e : Pattern) (i : Bool) := pick B v e i / peak B v i
def U (B : Box) (v : View) (e : Pattern) (i : Bool) := (1-pick B v e i)/peak B v i

def leftCost (B : Box) (v : View) (l : ℚ) : ℚ :=
  support B (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b))

def rightCost (B : Box) (v : View) (l : ℚ) : ℚ :=
  support B (R*(l*(-v.e*v.b)+v.a)) (R*(l*(v.e*v.a)+v.b))

def floorCost (B : Box) (v : View) : ℚ :=
  support B (-R*(-v.e*v.b)) (-R*(v.e*v.a))

abbrev Index := Option (Pattern × Bool × Bool)

/-- Pair (c,b) stands for c w ≤ b. The additional row bounds the plug
above the base when only the upper opening is used. -/
def row (B : Box) (v : View) : Index → ℚ × ℚ
  | none => if v.k = 0 then (-1,-floorCost B v) else (0,0)
  | some (e,i,j) =>
    let l := L B v e i
    let r := U B v e j
    (l+r,1-leftCost B v l-rightCost B v r)

def works (f : Index → ℚ × ℚ) (w : ℚ) : Prop := ∀ i, (f i).1*w ≤ (f i).2

def compatible (f : Index → ℚ × ℚ) : Prop :=
  (∀ i, (f i).1 = 0 → 0 ≤ (f i).2) ∧
    ∀ i j, (f i).1 < 0 → 0 < (f j).1 → (f j).2 * (f i).1 ≤ (f i).2 * (f j).1

def valid (B : Box) (v : View) : Prop :=
  v.p^2 + v.q^2 = 1 ∧ v.a^2 + v.b^2 = 1 ∧ v.e^2 = 1 ∧
  (∀ i, 0 ≤ lo B (pole v i) 0 ∧ hi B (pole v i) 0 ≤ 1) ∧
  0 < peak B v false ∧ (v.k ≠ 0 → peak B v true < 0)

def check (B : Box) (v : View) (w : ℚ) : Prop := valid B v ∧ works (row B v) w
def ok (B : Box) (v : View) : Prop := valid B v ∧ compatible (row B v)

instance (f w) : Decidable (works f w) := by unfold works;infer_instance
instance (f) : Decidable (compatible f) := by unfold compatible;infer_instance
instance (B v) : Decidable (valid B v) := by unfold valid;infer_instance
instance (B v w) : Decidable (check B v w) := by unfold check;infer_instance
instance (B v) : Decidable (ok B v) := by unfold ok;infer_instance

theorem eliminate (f : Index → ℚ × ℚ) (pos : ∃ i, 0 < (f i).1) :
    compatible f ↔ ∃ w, works f w := by
  constructor
  · rintro ⟨z,b⟩
    let S := Finset.univ.filter (fun i => 0 < (f i).1)
    have m : S.Nonempty := by
      obtain ⟨i,j⟩ := pos
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩⟩
    obtain ⟨j,p,h⟩ := Finset.exists_min_image S (fun i => (f i).2/(f i).1) m
    have pj := (Finset.mem_filter.mp p).2
    refine ⟨(f j).2/(f j).1,?_⟩
    intro i
    rcases lt_trichotomy (f i).1 0 with t|t|t
    · rw [←mul_div_assoc,div_le_iff₀ pj,mul_comm (f i).1]
      exact b i j t pj
    · rw [t,zero_mul];exact z i t
    · rw [mul_comm]
      exact (le_div_iff₀ t).mp (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩))
  · rintro ⟨w,g⟩
    constructor
    · intro i eq
      simpa only [eq,zero_mul] using g i
    · intro i j h k
      linarith only [mul_le_mul_of_nonpos_right (g j) h.le,mul_le_mul_of_nonneg_right (g i) k.le]

theorem check_iff {B : Box} {v : View} : ok B v ↔ ∃ w, check B v w := by
  have p (h : valid B v) : ∃ i, 0 < (row B v i).1 := by
    refine ⟨some (fun _ => false,false,false),?_⟩
    simp only [row,L,U,←add_div]
    exact div_pos (by linarith) h.2.2.2.2.1
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨w,z⟩ := (eliminate _ (p h)).mp k
    exact ⟨w,h,z⟩
  · rintro ⟨w,h,k⟩
    exact ⟨h,(eliminate _ (p h)).mpr ⟨w,k⟩⟩

#print axioms check_iff
end Five.Diamond9
