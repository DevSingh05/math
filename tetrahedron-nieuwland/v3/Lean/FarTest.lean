import FarTree
namespace Tetra.Far
set_option maxHeartbeats 5000000
abbrev W := I → ℤ
abbrev A := I → W

def table (v : Vertex) : A :=
  let a := D - v 0
  let b := D - v 1
  let c := D - v 2
  let d := D - v 3
  let e := D - v 4
  ![![0,D,a,b],![D,0,c,d],![a,c,0,e],![b,d,e,0]]

def inner (m : A) (a b : W) : ℤ := -(∑ i, ∑ j, a i * b j * m i j)
def transport (m : A) (a : W) : W := fun j => ∑ i, a i * m i j
def score (price : ℤ) (M : A) (a b : W) (v : Vertex) : ℤ :=
  inner (table v) (transport M a) (transport M b) - (100*price) * inner (table v) a b
def rankCheck (price : ℤ) (M : A) (p q : W) (v : Vertex) : Prop :=
  let a := score price M p p v
  let b := score price M p q v + score price M q p v
  let c := score price M q q v
  0 < a ∧ b^2 < 4*a*c
instance (price : ℤ) (M : A) (p q : W) (v : Vertex) : Decidable (rankCheck price M p q v) := by
  unfold rankCheck; dsimp; infer_instance

def low (x y t : ℤ) : Prop :=
  1731*D*100000^2 - 1250*(x+y)*100000^2 - 1250*(x-y)*t*100000 + 625*t*t*D < 0
instance (x y t : ℤ) : Decidable (low x y t) := by unfold low; infer_instance

def priceOK (base price : ℤ) : Prop :=
  0 < price ∧ 160000*(10146120000+51731*(10000-base))^2 ≤ price*10000000000^2
instance (base price : ℤ) : Decidable (priceOK base price) := by
  unfold priceOK; infer_instance

def floorOK (base : ℤ) (v : Vertex) : Prop :=
  base^2*D ≤ (D-v 0)*10000^2 ∧ base^2*D ≤ (D-v 4)*10000^2
instance (base : ℤ) (v : Vertex) : Decidable (floorOK base v) := by
  unfold floorOK; infer_instance

def patchAt (i : K) (v : Vertex) : Prop :=
  100*v 2 ≤ D ∧ 100*v 3 ≤ D ∧
  699276*D ≤ 1000000*v i ∧ 1000000*v 0 ≤ 719275*D ∧ 1000000*v 4 ≤ 719275*D ∧
  100*(v 0-v 1) ≤ D ∧ 100*(v 0-v 4) ≤ D ∧
  100*(v 4-v 0) ≤ D ∧ 100*(v 4-v 1) ≤ D

instance (i : K) (v : Vertex) : Decidable (patchAt i v) := by
  unfold patchAt; infer_instance

inductive Witness where
  | localFit
  | exclude (p : W)
  | thin (u v : ℤ)
  | gain (base price : ℤ) (M : A) (p q : W)

def leaf (s : Cell) : Witness → Prop
  | .localFit => (∀ j, patchAt 0 (s j)) ∨ (∀ j, patchAt 1 (s j)) ∨ (∀ j, patchAt 4 (s j))
  | .exclude p => (∑ i, p i) = 0 ∧ ∀ j, inner (table (s j)) p p < 0
  | .thin u v => ∀ j, low (s j 0) (s j 2) u ∧ low (s j 1) (s j 3) v
  | .gain base price M p q => priceOK base price ∧ (∀ j, floorOK base (s j)) ∧ (∀ i, (∀ j, 0 ≤ M i j) ∧ (∑ j, M i j) = 4000) ∧
       (∑ i, p i) = 0 ∧ (∑ i, q i) = 0 ∧ ∀ j, rankCheck price M p q (s j)

instance (s : Cell) (a : Witness) : Decidable (leaf s a) := by
  cases a <;> unfold leaf <;> infer_instance

def vec (x y z : ℤ) : W := ![x+y+z,x-y-z,-x+y-z,-x-y+z]
def bary (x y z : ℤ) : W := fun i => 1000 + vec x y z i

inductive Valid : Cell → Prop
  | finish {s : Cell} (w : Witness) (test : leaf s w) : Valid s
  | bisect {s : Cell} (i j : J) (hne : i ≠ j) (ok : halves s i j)
      (l : Valid (split s i j)) (r : Valid (split s j i)) : Valid s

end Tetra.Far
