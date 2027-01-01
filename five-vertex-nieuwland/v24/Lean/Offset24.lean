import Band22
/-! Arbitrary signed triangle offsets. A target vertex is free to use
both diagonals of the host quadrilateral. No edge of the target is
required to be parallel to a diagonal. -/
noncomputable section
namespace Five.Offset24
open Tetra FourVertex Real Tetra.Expansion Oblique14 Chord15
open Bulk20 (Box Lin marks eval)
open Select21 (row up width)
open Fold22 (folded shadow)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 34000
abbrev Tile := Fin 3 → Plane

def first (m : Tile) (w : ℝ) := marks (fun i => w*(m i).1)
def second (m : Tile) (s : ℝ) := marks (fun i => s*(m i).2)

def test (b : Box) (w R S s : ℝ) (m : Tile) :=
  ∃ (M : Lin) (k : ℝ), Grid16.trial^2 ≤ k ∧
    Metric22.certificate b (first m w) (second m s) M k R S

variable {a h x y u p q v d e T L w i j R S : ℝ} {Z : Plane} {P : Solid} {b : Box}
  {m : Tile} {W : Lift19.Target}

lemma exact_shadow (o : R^2+S^2=1) (hi : i^2=1) (_hj : j^2=1)
    (z : ∀ k, shot (row R S) up (W k) =
      Fold22.map L w (R*d+S*e) T i j (Z+m k)) (X Y : ℝ) :
    let A := eval (first m w) X Y
    let B := eval (second m (i*j)) X Y
    (A+B*(R*d+S*e))^2+(B*T)^2 ≤ ‖X • (W 1-W 0)+Y • (W 2-W 0)‖^2 := by
  intro A B
  let V := X • (W 1-W 0)+Y • (W 2-W 0)
  have l (k) : ⟪row R S,W k⟫=L+i*w*(Z.1+(m k).1)+j*(R*d+S*e)*(Z.2+(m k).2) :=
    congrArg Prod.fst (z k)
  have r (k) : ⟪up,W k⟫=j*T*(Z.2+(m k).2) := congrArg Prod.snd (z k)
  have k0 : i*⟪row R S,V⟫ = A+B*(R*d+S*e) := by
    simp only [V,inner_add_right,real_inner_smul_right,inner_sub_right,l,A,B,eval,first,second,marks]
    linear_combination (w*(X*((m 1).1-(m 0).1)+Y*((m 2).1-(m 0).1)))*hi
  have k1 : i*⟪up,V⟫ = B*T := by
    simp only [V,inner_add_right,real_inner_smul_right,inner_sub_right,r,B,eval,second,marks]
    ring
  obtain ⟨n,py,_⟩ := Add18.pythag (Opening22.frame o)
  change _ ≤ ‖V‖^2
  rw [←k0,←k1,mul_pow,mul_pow,hi,one_mul,one_mul,←py]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem placement (c : Cross a h x y u p q v) (o : R^2+S^2=1)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v))
    (inK : ∀ k, Fold22.map L w (R*(p-x)+S*(q-y)) (u+v) i j (Z+m k) ∈
      Opening22.host (family a h x y u p q v) R S)
    (hi : i^2=1) (hj : j^2=1) (ok : test b w R S (i*j) m) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  let P := family a h x y u p q v
  choose W hW eq using fun k => Contact13.lift_point P (row R S) up (inK k)
  obtain ⟨M,k,t,z⟩ := ok
  have pt := add_pos c.pu c.pv
  have pk := (sq_nonneg _).trans t
  apply Lift19.expand c Grid16.tpos hW
  apply Lift19.gram
  intro X Y ne
  rw [Lift19.evaluate _ pt]
  apply mul_pos (by unfold Grid16.length2;positivity)
  have s := Metric22.sound o pk loc z ne
  have r := Bulk20.projected_min a h (p-x) (q-y) (u+v) X Y (eval M X Y) pt
  have g := mul_le_mul t r (sq_nonneg _) pk
  unfold Metric22.cost at s
  have u0 := exact_shadow (m:=m) (Z:=Z) (W:=W) (w:=w) (L:=L) (d:=p-x) (e:=q-y) (T:=u+v)
    o hi hj eq X Y
  exact sub_pos.mpr ((g.trans_lt (sub_pos.mp s)).trans_le u0)

#print axioms exact_shadow
#print axioms placement
end Five.Offset24
