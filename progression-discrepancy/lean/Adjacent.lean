import Extreme

namespace Extreme
open Finset

/-- Area from a minimum cannot stay constant across two successive signs. -/
theorem area_pair (H : ℕ → ℤ) (hn : ∀ n, 0 ≤ H n)
    (hs : ∀ n, H (n+1) = H n + 1 ∨ H (n+1) = H n - 1) (n : ℕ) :
    1 ≤ H n + H (n+1) := by
  rcases hs n with a | a <;> have := hn n <;> have := hn (n+1) <;> omega

/-- Evaluating an integer linear form on a corner of a finite grid. -/
theorem grid_dot {ι : Type} [DecidableEq ι] (I : Finset ι)
    (v w : ι → ℤ) (j : ι) (hj : j ∈ I) (k : ℤ) :
    ∑ i ∈ I, (v i + if i = j then k else 0) * w i =
      (∑ i ∈ I, v i * w i) + k * w j := by
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  apply congrArg ((∑ i ∈ I, v i * w i) + ·)
  rw [sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hi; simp [hi]

/-- Equal overshoot leaves the prescribed scaled increment exactly. -/
theorem equal_error {A B u k v w e : ℤ}
    (hA : A - (u + k*v) = e) (hB : B - (u + k*(v+w)) = e) :
    B-A = k*w := by
  linarith

/-- Consecutive zero cuts allow fixed lane order and a common multiplier. -/
theorem corner_moment {q M A B k w t : ℤ}
    (hM : q ∣ M - (A-B)) (hA : B-A = k*w) (hw : q ∣ w+t) :
    q ∣ M - k*t := by
  rcases hM with ⟨m,hm⟩
  rcases hw with ⟨u,hu⟩
  refine ⟨m-k*u, ?_⟩
  calc
    M - k*t = (M - (A-B)) - k*(w+t) := by linarith
    _ = _ := by rw [hm,hu]; ring

/-- The translated faces used in the colour focusing step. -/
theorem lift_face (p a r e A : ℤ) :
    (p+A*r) - (a+A)*r + (a+A)*e = (p-a*r+a*e) + A*e := by
  ring

theorem lift_base (p a r A : ℤ) :
    (p+A*r) - (a+A)*r = p-a*r := by
  ring

/-- Opposite orientations of the same area difference give a delay. -/
theorem repeat_delay {L m n A B D : ℤ}
    (hd : L ∣ B-A) (hl : 1 ≤ B-A) (hu : B-A ≤ D*(n-m)) :
    L ≤ D*(n-m) := by
  exact (Int.le_of_dvd (by omega) hd).trans hu

end Extreme
