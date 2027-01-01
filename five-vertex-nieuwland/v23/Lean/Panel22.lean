import Stencil22
/-! Pull the three chosen points back into the solid. Squared distances
cannot decrease in a simultaneous lift. The sign reflects the relative
order of the two diagonals in the host view. -/
noncomputable section
namespace Five.Panel22
open Tetra FourVertex Real Tetra.Expansion Oblique14 Chord15
open Bulk20 (Box Lin marks eval)
open Stencil22 (Tile coord first second test wins)
open Select21 (row up width)
open Fold22 (folded shadow)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 34000
variable {a h x y u p q v d e T L w i j R S : ℝ} {Z : Plane} {P : Solid} {b : Box}
  {m : Tile} {W : Lift19.Target}

lemma exact_shadow (o : R^2+S^2=1) (hi : i^2=1) (_hj : j^2=1)
    (z : ∀ k, shot (row R S) up (W k) =
      Fold22.map L w (R*d+S*e) T i j (Z+coord m k)) (X Y : ℝ) :
    let A := eval (first m w) X Y
    let B := eval (second m (i*j)) X Y
    (A+B*(R*d+S*e))^2+(B*T)^2 ≤ ‖X • (W 1-W 0)+Y • (W 2-W 0)‖^2 := by
  intro A B
  let V := X • (W 1-W 0)+Y • (W 2-W 0)
  have l (k) : ⟪row R S,W k⟫=L+i*w*(Z.1+(coord m k).1)+j*(R*d+S*e)*(Z.2+(coord m k).2) :=
    congrArg Prod.fst (z k)
  have r (k) : ⟪up,W k⟫=j*T*(Z.2+(coord m k).2) := congrArg Prod.snd (z k)
  have k0 : i*⟪row R S,V⟫ = A+B*(R*d+S*e) := by
    simp only [V,inner_add_right,real_inner_smul_right,inner_sub_right,l,A,B,eval,first,second,marks]
    linear_combination (w*(X*((coord m 1).1-(coord m 0).1)+Y*((coord m 2).1-(coord m 0).1)))*hi
  have k1 : i*⟪up,V⟫ = B*T := by
    simp only [V,inner_add_right,real_inner_smul_right,inner_sub_right,r,B,eval,second,marks]
    ring
  obtain ⟨n,py,_⟩ := Add18.pythag (Opening22.frame o)
  change _ ≤ ‖V‖^2
  rw [←k0,←k1,mul_pow,mul_pow,hi,one_mul,one_mul,←py]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem placement (c : Cross a h x y u p q v) (o : R^2+S^2=1)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v))
    (inK : ∀ k, Fold22.map L w (R*(p-x)+S*(q-y)) (u+v) i j (Z+coord m k) ∈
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

theorem uniform (c : Cross a h x y u p q v) (o : R^2+S^2=1)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v))
    (pw : 0<w) (kw : w≤width a h R S) (ok : wins b w R S) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  obtain ⟨L,i,j,X,r,hi,hj,l,k,t,f,ins⟩ := Opening22.opening c pw kw
  obtain ⟨m,g,cert⟩ := ok (i*j) (by rw [mul_pow,hi,hj,mul_one]) X r l k t f
  have cv : Convex ℝ (Opening22.host (family a h x y u p q v) R S) := convex_convexHull ℝ _
  obtain ⟨Z,mem⟩ := Stencil22.corners (Fold22.convex cv) ins l k t f g
  exact placement (L:=L) (m:=m) (Z:=Z) (w:=w) c o loc mem hi hj cert

theorem lower (c : Cross a h x y u p q v) (o : R^2+S^2=1)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v))
    (pw : 0<w) (kw : w≤width a h R S) (ok : wins b w R S) :
    Grid16.trial < number (hull (family a h x y u p q v)) :=
  Lift19.lower (Oblique14.full c.ph c.pu) Grid16.tpos (uniform c o loc pw kw ok)
#print axioms placement
#print axioms uniform
#print axioms lower
end Five.Panel22
