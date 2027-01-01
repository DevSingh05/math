import Passage22
import Center23Edges
import Center23Triangle
/-! Even after choosing both frames again, a triangle of host vertices
that uses a pole cannot contain the five projected points at scale one. -/
noncomputable section
namespace Five.Center23
open Tetra FourVertex Real Chord15 Oblique14 Tetra.Expansion
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {a h x y u p q v s : ℝ} {A B : Space} {i j k : Vertex}

theorem one_pole (m : Central a h x y u p q v) (l : i∈base) (t : j∈base) (ne : i≠j)
    (r : k=3 ∨ k=4) (fit : projected (family a h x y u p q v) i j k s) : s<0.987 := by
  by_contra! large
  let P := family a h x y u p q v
  have h1 := near_pole m i k l r
  have h2 := near_pole m j k t r
  have h3 := near_base m i j l t ne
  have low := diameter (central_wide m) i j k (by linarith only [large]) fit
  have high : median P i j k≤0.7082 := by
    apply le_of_sq_le_sq _ (by norm_num)
    unfold P;linarith only [identity (family a h x y u p q v) i j k,h1,h2,h3]
  unfold P at high
  linarith only [low,large,high]

theorem two_poles (m : Central a h x y u p q v) (l : i∈base)
    (fit : projected (family a h x y u p q v) 3 4 i s) : s<0.807 := by
  by_contra! large
  let P := family a h x y u p q v
  have h1 := near_pole m i 3 l (.inl rfl)
  have h2 := near_pole m i 4 l (.inr rfl)
  have h3 := near_span m
  have low := diameter (central_wide m) 3 4 i (by linarith only [large]) fit
  have high : median P 3 4 i≤0.579 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have e := identity P 3 4 i
    rw [dist_comm (P i) (P 3),dist_comm (P i) (P 4)] at e
    unfold P at e ⊢
    linarith only [e,h1,h2,h3]
  unfold P at high
  linarith only [low,large,high]

lemma third (l : i∈base) (t : j∈base) (ne : i≠j) :
    ∃ k : Vertex, ∀ f : Vertex → ℝ, f i+f j+f k=f 0+f 1+f 2 := by
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at l t
  rcases l with rfl|rfl|rfl <;>rcases t with rfl|rfl|rfl <;>
    first | exact False.elim (ne rfl)
          | (refine ⟨0,?_⟩;intro f;ring1)
          | (refine ⟨1,?_⟩;intro f;ring1)
          | (refine ⟨2,?_⟩;intro f;ring1)

/-- In every view one projected point exceeds the support of these
three vertices by more than 0.1 in some unit direction. -/
theorem lost_one (m : Central a h x y u p q v) (l : i∈base) (t : j∈base) (ne : i≠j)
    (r : k=3 ∨ k=4) (o : Ortho2 A B) :
    gap (family a h x y u p q v) A B {i,j,k} 0.1 := by
  by_contra n
  obtain ⟨f,e,_,box,wide,g⟩ := missing o (central_wide m) (central_balance m) i j k n
  obtain ⟨b,eq⟩ := third l t ne
  rw [←eq f,abs_le] at g
  rcases r with rfl|rfl
  · linarith only [g,box b,box 4,e,wide]
  linarith only [g,box b,box 3,e,wide]

theorem lost_two (m : Central a h x y u p q v) (l : i∈base) (o : Ortho2 A B) :
    gap (family a h x y u p q v) A B {3,4,i} 0.175 := by
  by_contra n
  obtain ⟨f,e,_,box,wide,g⟩ := missing o (central_wide m) (central_balance m) 3 4 i n
  rw [abs_le] at g
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl|rfl|rfl <;> linarith only [g,box 0,box 1,box 2,e,wide]
#print axioms stability
#print axioms one_pole
#print axioms two_poles
#print axioms lost_one
#print axioms lost_two
end Five.Center23
