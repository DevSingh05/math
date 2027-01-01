import Stack23
import Optimal23
/-! Independent pole fractions give an exact full-polygon formulation.
A single common weight is a restriction used only for the search. -/
noncomputable section
namespace Five.Free23
open Tetra FourVertex Real Segment23 Opening23 Stack23
open Triple22 (fit)
set_option maxHeartbeats 4000000
set_option maxRecDepth 31000

abbrev Weights := Vertex → ℝ

def loose (P : Vertex → Plane) (a h : ℝ) (b : Weights) :=
  ∃ t : Plane, ∀ i, let y := P i+t
                    0≤y.2 ∧ a*y.2≤h*y.1 ∧ h*y.1+(1-a)*y.2≤h*(1-b i)

def free (a h : ℝ) (W D : Plane) (Y : Vertex → Plane) :=
  ∃ l w : Weights, (∀ i, 0≤w i ∧ w i≤l i ∧ l i≤1) ∧
    ∀ i j k, price a h (fun n => Y n - l n • W - w n • D) i j k ≤ h*(1-l k)

variable {a h : ℝ} {Y : Vertex → Plane} {l : Weights} {W D : Plane}

theorem plane (ph : 0<h) :
    loose Y a h l ↔ ∀ i j k, price a h Y i j k≤h*(1-l k) := by
  constructor
  · rintro ⟨t,g⟩ i j n
    have t0 := (g i).1
    have t1 := (g j).2.1
    have t2 := (g n).2.2
    simp only [Prod.fst_add,Prod.snd_add] at t0 t1 t2
    unfold price
    linarith only [t0,t1,t2]
  intro b
  obtain ⟨i,_,lo⟩ := Finset.exists_max_image Finset.univ (fun i => -(Y i).2) Finset.univ_nonempty
  obtain ⟨j,_,le⟩ := Finset.exists_max_image Finset.univ
    (fun j => a*(Y j).2-h*(Y j).1) Finset.univ_nonempty
  let t := (a*(Y j).2-h*(Y j).1-a*(Y i).2)/h
  have e : t*h=a*(Y j).2-h*(Y j).1-a*(Y i).2 := div_mul_cancel₀ _ ph.ne'
  refine ⟨(t,-(Y i).2),?_⟩
  intro n
  have c := b i j n
  unfold price at c
  dsimp only [Prod.fst_add,Prod.snd_add]
  split_ands <;> linarith only [e,c,lo n (Finset.mem_univ n),le n (Finset.mem_univ n)]

theorem full (ph : 0<h) :
    (∃ t : Plane,∀ i, Y i+t∈polygon a h W D) ↔ free a h W D Y := by
  constructor
  · rintro ⟨t,f⟩
    choose l lo hi e using fun i => (Stack23.union ph).mp (f i)
    choose w pos b q using e
    refine ⟨l,w,fun i => ⟨pos i,b i,hi i⟩,(plane ph).mp ⟨t,fun i => ?_⟩⟩
    dsimp only
    rw [←add_sub_right_comm,←add_sub_right_comm]
    exact q i
  rintro ⟨l,w,p,f⟩
  obtain ⟨t,k⟩ := (plane ph).mpr f
  refine ⟨t,fun i => (Stack23.union ph).mpr ⟨l i,(p i).1.trans (p i).2.1,(p i).2.2,
    w i,(p i).1,(p i).2.1,?_⟩⟩
  dsimp only
  rw [add_sub_right_comm,add_sub_right_comm]
  exact k i

theorem sliding (ph : 0<h) (k : Optimal23.offer a h D Y) (W : Plane) :
    free a h W D Y := by
  obtain ⟨l,lo,hi,t,g⟩ := (Optimal23.exact ph).mpr k
  apply (full ph).mp
  refine ⟨t+l • W,fun i => (Stack23.union ph).mpr ⟨l,lo,hi,?_⟩⟩
  rw [←add_assoc,add_sub_cancel_right]
  exact g i
#print axioms full
#print axioms sliding
end Five.Free23
