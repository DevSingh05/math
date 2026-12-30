import Passage13
/-! Independent height and height-difference cells with a variable price.
Old camera data is rechecked after rescaling and local subdivision. -/
namespace Five.Tube14
open Tetra Tetra.Expansion Cam FourVertex
open Shape13 (body)
open Shape13.Board (Region pts inside taller anchor anchored)
set_option maxRecDepth 45000
set_option maxHeartbeats 5500000
variable {r : ℤ}

def bill (r : ℤ) (B : Region) (c : Camera) (i k : Vertex) :=
  let A j := project c.host (pts B (c.path j))
  side (con D) (con r) (den c.host) (den c.plug) c.shift
    (A i) (A (c.next i)) (project c.plug (pts B k))

def certified (r : ℤ) (B : Region) (c : Camera) :=
  admissible c ∧ ∀ i k, 0 < low (bill r B c i k)
instance (r B c) : Decidable (certified r B c) := by unfold certified;infer_instance

noncomputable section
variable {x : Shift} {c : Camera} {B : Region}
theorem placement {P : Solid} (u : cube x) (p : anchored B P x) (h : certified r B c) :
    Witness P ((r:ℝ)/D) := by
  obtain ⟨⟨a,b,d,f,y,z⟩,ok⟩ := h
  let U := Aim x c.host
  let W := Aim x c.plug
  have lu := camera_link (x:=x) a
  have lw := camera_link (x:=x) b
  have hp : 0 < den U := (den_link u lu).pos u y
  have pp : 0 < den W := (den_link u lw).pos u z
  let S := (fun i => view U (P (c.path i)))
  let t := ((M:ℝ)*D)⁻¹ • Cam.delta x c
  refine ⟨_,_,_,_,t,orthogonal U hp,orthogonal W pp,fun k => ?_⟩
  have sub : convexHull ℝ (Set.range S) ⊆ panel P (Cam.row (xx U) (den U)) (Cam.row (yy U) (den U)) :=
    convexHull_mono (Set.range_subset_iff.mpr fun i => ⟨c.path i,rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro i
  right
  refine ⟨c.next i,?_⟩
  have e : Related x c.shift (Cam.delta x c) := ⟨Has.actual _ d x,Has.actual _ f x⟩
  have q := (side_link u (Has.const D x) (Has.const r x) (den_link u lu) (den_link u lw)
    e (project_link u lu (p (c.path i))) (project_link u lu (p (c.path (c.next i))))
    (project_link u lw (p k))).pos u (ok i k)
  rw [proj_id _ _ _ hp,proj_id _ _ _ hp,proj_id _ _ _ pp] at q
  exact sign_id _ _ _ _ _ (by norm_num [M]) (by norm_num [D]) hp pp q

def covers (r : ℤ) (B : Region) : Prop :=
  ∀ h t : ℝ, inside B h t → h ≤ taller B h t ∨ B.gap=true →
    Witness (body h (taller B h t)) ((r:ℝ)/D)

theorem leaf (q : certified r B c) : covers r B := by
  intro h t m _
  obtain ⟨x,y,z⟩ := anchor m
  have k := placement y z q
  exact k
theorem split0 {l u a b k : ℤ} {g : Bool}
    (L : covers r ⟨l,k,a,b,g⟩) (R : covers r ⟨k,u,a,b,g⟩) : covers r ⟨l,u,a,b,g⟩ := by
  rintro h t ⟨⟨v,w⟩,y⟩ m
  rcases le_total (1000000000000*h) (k:ℝ) with p|p
  · exact L h t ⟨⟨v,p⟩,y⟩ m
  exact R h t ⟨⟨p,w⟩,y⟩ m

theorem split1 {l u a b k : ℤ} {g : Bool}
    (L : covers r ⟨l,u,a,k,g⟩) (R : covers r ⟨l,u,k,b,g⟩) : covers r ⟨l,u,a,b,g⟩ := by
  rintro h t ⟨x,⟨v,w⟩⟩ m
  rcases le_total (1000000000000*t) (k:ℝ) with p|p
  · exact L h t ⟨x,⟨v,p⟩⟩ m
  exact R h t ⟨x,⟨p,w⟩⟩ m

theorem vacant {l u a b : ℤ} (z : b < l) : covers r ⟨l,u,a,b,false⟩ := by
  rintro h t ⟨⟨v,_⟩,⟨_,w⟩⟩ (m | m)
  · have k : (b:ℝ)<l := by exact_mod_cast z
    change h ≤ t at m
    dsimp only at v w
    linarith
  cases m

#print axioms leaf
end
end Five.Tube14
