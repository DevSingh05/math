import Segment23
/-! Translation elimination for a weighted opening. The three
active moving indices need not coincide. The two views are independent. -/
noncomputable section
namespace Five.Opening23
open Tetra FourVertex Real Tetra.Expansion Oblique14 Segment23
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

structure Cut where
  cam : View
  mass : ℝ
  w : Vertex → ℝ
  inside : ∀ i, 0≤w i ∧ w i≤mass
  cap : mass<1

def image (V : View) (Z : Space) := Z 0 • V.X+Z 1 • V.p+Z 2 • V.q
def aim (P : Solid) (k : Cut) (D : Plane) (i : Vertex) := image k.cam (P i)-k.w i • D

def price (a h : ℝ) (Z : Vertex → Plane) (i j k : Vertex) :=
  -(Z i).2+a*(Z j).2-h*(Z j).1+(1-a)*(Z k).2+h*(Z k).1

def room (a h b : ℝ) (Z : Vertex → Plane) :=
  ∀ i j k, price a h Z i j k ≤ h*(1-b)

def place (a h b : ℝ) (Z : Vertex → Plane) :=
  ∃ t : Plane, ∀ i, let y := Z i+t
                    0≤y.2 ∧ a*y.2≤h*y.1 ∧ h*y.1+(1-a)*y.2≤h*(1-b)

variable {a h x y u p q v l : ℝ} {Z : Vertex → Plane} {k : Cut}

theorem translation (ph : 0<h) : room a h l Z ↔ place a h l Z := by
  constructor
  · intro b
    obtain ⟨i,_,lo⟩ := Finset.exists_max_image Finset.univ (fun i => -(Z i).2) Finset.univ_nonempty
    obtain ⟨j,_,le⟩ := Finset.exists_max_image Finset.univ
        (fun j => a*(Z j).2-h*(Z j).1) Finset.univ_nonempty
    let t := (a*(Z j).2-h*(Z j).1-a*(Z i).2)/h
    have e : t*h=a*(Z j).2-h*(Z j).1-a*(Z i).2 := div_mul_cancel₀ _ ph.ne'
    refine ⟨(t,-(Z i).2),?_⟩
    intro n
    have c := b i j n
    unfold price at c
    dsimp only [Prod.fst_add,Prod.snd_add]
    split_ands <;> linarith only [e,c,lo n (Finset.mem_univ n),le n (Finset.mem_univ n)]
  rintro ⟨t,g⟩ i j n
  have t0 := (g i).1
  have t1 := (g j).2.1
  have t2 := (g n).2.2
  simp only [Prod.fst_add,Prod.snd_add] at t0 t1 t2
  unfold price
  linarith only [t0,t1,t2]

theorem fit (ph : 0<h)
    (ok : room a h k.mass (aim (family a h x y u p q v) k (drift k.cam (p-x) (q-y) (u+v)))) :
    let P := family a h x y u p q v
    let V := k.cam
    ∃ t : Plane, ∀ i, Grid16.trial • shot V.c V.d (P i)+t ∈ panel P V.a V.b := by
  intro P V
  obtain ⟨t,e⟩ := (translation ph).mp ok
  refine ⟨shot V.a V.b (onPlane t)+k.mass • shot V.a V.b (P 3),?_⟩
  intro i
  have w : image V (P i)+t ∈ aperture a h k.mass (drift V (p-x) (q-y) (u+v)) := by
    refine ⟨k.w i,(k.inside i).1,(k.inside i).2,?_⟩
    rw [add_sub_right_comm]
    exact e i
  rw [V.moving,←add_assoc,←linear]
  exact Segment23.inside V ph w

theorem valid (ph : 0<h)
    (ok : room a h k.mass (aim (family a h x y u p q v) k (drift k.cam (p-x) (q-y) (u+v)))) :
    Witness (family a h x y u p q v) Grid16.trial := by
  obtain ⟨t,e⟩ := fit ph ok
  exact ⟨_,_,_,_,t,k.cam.host,k.cam.plug,e⟩
#print axioms translation
#print axioms fit
#print axioms valid
end Five.Opening23
