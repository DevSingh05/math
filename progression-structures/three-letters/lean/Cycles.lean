import Mathlib.Tactic

/-! Finite checks for the proof with a basis of loops.
The coordinates of a path are its shift multiplier and the
evaluation of its signed Laurent polynomial. -/
namespace EndpointCycles
open Finset

section Path
variable {K : Type*} [Field K]

def join (a b : K × K) : K × K := (a.1*b.1, a.2+a.1*b.2)
noncomputable def back (a : K × K) : K × K := (a.1⁻¹, -a.1⁻¹*a.2)
def fits (a : K × K) (x y : K) : Prop := a.2 = x - a.1*y

theorem concat (a b c : K × K) :
    join (join a b) c = join a (join b c) := by
  ext <;> simp only [join] <;> ring

theorem cancel (a : K × K) (h : a.1 ≠ 0) :
    join a (back a) = (1,0) ∧ join (back a) a = (1,0) := by
  constructor <;> ext <;> simp only [join,back] <;> field_simp <;> ring

theorem insert_tree (a c b : K × K) (h : c.1 ≠ 0) :
    join (join a (back c)) (join c b) = join a b := by
  rw [concat, ← concat (back c), (cancel c h).2]
  simp [join]

theorem fits_join {a b : K × K} {x y z : K} (ha : fits a x y) (hb : fits b y z) :
    fits (join a b) x z := by
  unfold fits at *
  simp only [join, ha, hb]
  ring

theorem fits_back {a : K × K} {x y : K} (ha : fits a x y) (h : a.1 ≠ 0) :
    fits (back a) y x := by
  unfold fits at *
  simp only [back,ha]
  field_simp
  ring

theorem commute {a b : K × K} {x : K} (ha : fits a x x) (hb : fits b x x) :
    join a b = join b a := by
  ext <;> simp only [join, show a.2 = _ from ha, show b.2 = _ from hb] <;> ring

theorem potential {G : Type*} [AddCommGroup G] [Fintype G]
    (u v s : G → K) (e : G → K) (t : G)
    (h : ∀ i, s i = u i - v (i-t)) (he : ∀ i, e (i+t) = e i * e t) :
    fits (e t, ∑ i, e i * s i) (∑ i, e i * u i) (∑ i, e i * v i) := by
  unfold fits
  simp only [h,mul_sub,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun i => e i*v (i-t)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, he]
  ring

theorem phase_zero {a b c : K} (p q : K) (h : a = p * (1-c)) (k : b = q * (1-c)) :
    a + b = (p+q)*(1-c) := by rw [h,k,add_mul]

/-- The corrected endpoints agree across each cut. -/
theorem adjusted_vertices {a c q : K × K} {x y : K}
    (hcut : fits q x y) (hc : c = join a q) :
    a.2 + a.1*x = c.2 + c.1*y := by
  rw [hc]
  unfold fits at hcut
  simp only [join,hcut]
  ring

theorem corrected {a b w : K × K} {x y : K}
    (hw : fits w x y) (hb : b.1 ≠ 0) :
    fits (join (join a w) (back b))
      (a.2+a.1*x) (b.2+b.1*y) := by
  apply fits_join
  · exact fits_join (by unfold fits; ring) hw
  · exact fits_back (by unfold fits; ring) hb

end Path

section ModTwo
open Polynomial
/-- A nonzero cut length cannot satisfy both divisibility at its roots
and the sign-word identity over the field of two elements. -/
theorem cut_obstruction (n : ℕ) (hn : 0 < n) (P : Polynomial (ZMod 2))
    (div : X^n-1 ∣ P) (word : (X-1)*P = X^n-1) : False := by
  have hne : (X^n-1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro eq
    have ht := congrArg (Polynomial.eval 0) eq
    simp [zero_pow hn.ne'] at ht
  obtain ⟨Q,hQ⟩ := div
  have h : (X-1)*Q = 1 := by
    apply mul_left_cancel₀ hne
    rw [mul_one,mul_left_comm, ← hQ]
    exact word
  have hp := congrArg (Polynomial.eval 1) h
  simp at hp
end ModTwo

section Integers

/-- The least and greatest partial sums of an included sample fill
the entire permitted range when its width equals that of the ambient one. -/
theorem full_range {a b m n M N : ℤ} (lo : m ≤ a+b)
    (hi : a+b+n ≤ m+M) (same : n=M) (cut : N=a+b) :
    N=m := by omega

theorem nonzero_mod_two (n : ℕ) (f : ℕ → ℤ)
    (signs : ∀ i, f i = 1 ∨ f i = -1) :
    (∑ i ∈ range n, f i) % 2 = (n:ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases signs n with hh|hh <;> omega

theorem parity_step {b c d : ℤ} (g : ℤ)
    (ha : b = g*d) (h : c % 2 = d % 2) (hc : c=0) :
    2*g ∣ b := by
  refine ⟨d/2,?_⟩
  have hd : d = 2*(d/2) := by omega
  linear_combination ha + g*hd

theorem forbidden_collision {a b w v p l : ℤ}
    (h : p ∣ a) (hb : IsCoprime p b)
    (hl : IsCoprime l a) (cp : p ∣ a*w+b*v)
    (cl : l ∣ a*w+b*v) (hv : v.natAbs < p.natAbs)
    (hw : w.natAbs < l.natAbs) : w=0 ∧ v=0 := by
  have h₁ : p ∣ b*v := by
    simpa using dvd_sub cp (dvd_mul_of_dvd_left h w)
  have h₂ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hb.dvd_of_dvd_mul_left h₁) hv
  rw [h₂, mul_zero,add_zero] at cl
  exact ⟨Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hl.dvd_of_dvd_mul_left cl) hw,h₂⟩

end Integers

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem collapse {ι : Type*} (f : V →ₗ[K] W) (L : Submodule K W)
    (mass : ¬ LinearMap.range f ≤ L)
    (col : ι → V) (all : ∀ i, f (col i) ∈ L) :
    Submodule.span K (Set.range col) ≠ ⊤ := by
  intro ht
  have h : Submodule.span K (Set.range col) ≤ L.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all i
  rw [ht] at h
  exact mass (LinearMap.range_le_iff_comap.mpr (top_unique h))

theorem inaccessible {f : V →ₗ[K] V} (inj : Function.Injective f)
    {z : V} (hz : z ≠ 0) (k : ℕ) : (f^[k]) z ≠ 0 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (inj (h.trans (map_zero f).symm))

theorem fixed_kernel (f : V →ₗ[K] V)
    (h : ∀ x, f (f x) = 0 → f x = 0)
    (x : V) (k : ℕ) (hk : (f^[k]) x = 0) : f x = 0 := by
  induction k generalizing x with
  | zero =>
    change x = 0 at hk
    simpa only [hk] using map_zero f
  | succ k ih =>
    apply h
    exact ih (f x) (by rwa [Function.iterate_succ_apply] at hk)

end Linear

/-- If all mixed differences vanish, an array of signs depends on
at most one coordinate. -/
theorem rectangle {α β : Type*} (S : α → β → ℤ)
    (h : ∀ i j, S i j = 1 ∨ S i j = -1)
    (mix : ∀ i k j l, S i j - S k j + S k l - S i l = 0) :
    (∀ i k j, S i j = S k j) ∨ (∀ i j l, S i j = S i l) := by
  by_cases he : ∀ i k j, S i j = S k j
  · exact Or.inl he
  push Not at he
  obtain ⟨i,k,j,hneq⟩ := he
  have fixed_row (l : β) : S i l = S i j := by
    have a := h i j
    have b := h k j
    have c := h i l
    have d := h k l
    have g := mix i k j l
    omega
  exact Or.inr fun a b c => by linarith [mix i a b c, fixed_row b, fixed_row c]

theorem complexity (p : ℕ → ℕ) (k : ℕ)
    (drop : ∀ a : ℕ, ∃ n ≥ k, p n + a < 3*n) :
    ∃ i ≥ k, p (i+1) ≤ p i + 2 := by
  by_contra! big
  have growth (j : ℕ) : 3*j ≤ p (k+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [← Nat.add_assoc]
      have h := big (k+j) (by omega)
      omega
  obtain ⟨n,hn,hu⟩ := drop (3*k)
  have h := growth (n-k)
  rw [Nat.add_sub_of_le hn] at h
  omega

#print axioms concat
#print axioms cancel
#print axioms insert_tree
#print axioms fits_join
#print axioms fits_back
#print axioms commute
#print axioms potential
#print axioms phase_zero
#print axioms adjusted_vertices
#print axioms corrected
#print axioms cut_obstruction
#print axioms full_range
#print axioms nonzero_mod_two
#print axioms parity_step
#print axioms forbidden_collision
#print axioms collapse
#print axioms inaccessible
#print axioms fixed_kernel
#print axioms rectangle
#print axioms complexity
end EndpointCycles
