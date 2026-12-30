import Mathlib.Tactic

/-! A reversal keeps the squared modulus of the word polynomial.
For the two neighbouring digit lengths the same operation produces a
constant row. Site numbers start at zero. -/

noncomputable section
namespace ReverseRows
open Finset
open scoped ComplexConjugate

def flip (u : ℕ → ℝ) (d n : ℕ) : ℝ := u (d - 1 - n)

def poly (w : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range N, (w j : ℂ) * z^j

def word (A u : ℕ → ℝ) (Q n : ℕ) : ℝ :=
  A (n % Q) * u (n / Q)

theorem reflected (u : ℕ → ℝ) (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    poly (flip u d) d z = z^(d-1) * conj (poly u d z) := by
  have cz : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  unfold poly
  rw [← sum_range_reflect (fun j => (↑(flip u d j) : ℂ) * z^j) d,
    map_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  simp only [flip,show d-1-(d-1-j) = j by omega, map_mul,
    Complex.conj_ofReal, map_pow]
  have e : z^(d-1-j) * z^j = z^(d-1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ d-1)]
  rw [← e]
  calc
    _ = (u j : ℂ) * z^(d-1-j) * (z * conj z)^j := by rw [cz,one_pow,mul_one]
    _ = _ := by rw [mul_pow]; ring

theorem equal_energy (u : ℕ → ℝ) (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly (flip u d) d z‖ ^ 2 = ‖poly u d z‖ ^ 2 := by
  rw [reflected u d hz,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_conj]

theorem digit (A u : ℕ → ℝ) {Q t : ℕ} (ht : t < Q) (k : ℕ) :
    word A u Q (k*Q + t) = A t * u k := by
  have e : (k*Q+t)/Q = k := by
    rw [Nat.mul_comm k, Nat.mul_add_div (by omega : 0 < Q), Nat.div_eq_of_lt ht,
      Nat.add_zero]
  rw [word,e,Nat.mul_add_mod_of_lt ht]

theorem split_terms (f : ℕ → ℂ) (d Q : ℕ) :
    (∑ n ∈ range (d*Q), f n) =
    ∑ i ∈ range d, ∑ j ∈ range Q, f (i*Q+j) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem factor (A u : ℕ → ℝ) (Q d : ℕ) (z : ℂ) :
    poly (word A u Q) (d*Q) z = poly u d (z^Q) * poly A Q z := by
  unfold poly
  rw [split_terms, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [digit A u h i,Complex.ofReal_mul,pow_add,← pow_mul,Nat.mul_comm Q i]
  ring

theorem word_energy (A u : ℕ → ℝ) (Q d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly (word A (flip u d) Q) (d*Q) z‖^2 =
    ‖poly (word A u Q) (d*Q) z‖^2 := by
  have h : ‖z^Q‖ = 1 := by rw [norm_pow,hz,one_pow]
  rw [factor, factor, norm_mul, norm_mul, mul_pow, mul_pow, equal_energy u d h]

theorem left_reading (A u : ℕ → ℝ) {d a k : ℕ} (ha : a < d) (hk : k ≤ a) :
    word A u (d+1) (a+k*d) = A (a-k) * u k := by
  have e : a+k*d = k*(d+1)+(a-k) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [e,digit A u (by omega : a-k < d+1)]

theorem right_reading (A u : ℕ → ℝ) {d a k : ℕ} (ha : a < k) (hk : k ≤ d) :
    word A u (d+1) (a+k*d) = A (d+1+a-k) * u (k-1) := by
  have e : a+k*d = (k-1)*(d+1)+(d+1+a-k) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    have e' : d ≤ k*d := Nat.le_mul_of_pos_left d (by omega)
    omega
  rw [e,digit A u (by omega : d+1+a-k < d+1)]

theorem inside {d a k : ℕ} (ha : a < d) (hk : k ≤ d) :
    a+k*d < d*(d+1) := by
  have h := Nat.mul_le_mul_right d hk
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem constant_row (A u : ℕ → ℝ) {d k : ℕ}
    (agree : ∀ i < d, A i = u i) (signs : ∀ i < d, u i = 1 ∨ u i = -1)
    (hk : k < d) : word A (flip u d) (d+1) (d-1+k*d) = 1 := by
  rw [left_reading _ _ (by omega : d-1 < d) (by omega : k ≤ d-1),
    agree _ (by omega),flip]
  rcases signs (d-1-k) (by omega) with h|h <;> rw [h] <;> norm_num

theorem complete_score (A u : ℕ → ℝ) {d : ℕ}
    (agree : ∀ i < d, A i = u i) (signs : ∀ i < d, u i = 1 ∨ u i = -1) :
    (∑ k ∈ range d, word A (flip u d) (d+1) (d-1+k*d)) = d := by
  calc
    _ = ∑ _k ∈ range d, (1:ℝ) := sum_congr rfl fun _ hk =>
      constant_row A u agree signs (mem_range.mp hk)
    _ = _ := by simp

theorem nearby_row (A u : ℕ → ℝ) {d k : ℕ}
    (agree : ∀ i < d, A i = u i) (signs : ∀ i < d, u i = 1 ∨ u i = -1)
    (hk : k < d) : word A u (d+1) (k*(d+2)) = 1 := by
  rw [show k*(d+2) = k*(d+1)+k by ring,digit A u (by omega : k < d+1),agree k hk]
  rcases signs k hk with h|h <;> rw [h] <;> norm_num

/-- A fixed low digit leaves the step in the higher word unchanged. -/
theorem lift_step (W V : ℕ → ℝ) {Q r : ℕ} (hr : r < Q) (a k h : ℕ) :
    word W V Q (a*Q+r+k*(Q*h)) = W r * V (a+k*h) := by
  rw [show a*Q+r+k*(Q*h) = (a+k*h)*Q+r by ring, digit W V hr]

theorem lift_sum (W V : ℕ → ℝ) {Q r : ℕ} (hr : r < Q) (a h n : ℕ) :
    (∑ k ∈ range n, word W V Q (a*Q+r+k*(Q*h))) =
      W r * ∑ k ∈ range n, V (a+k*h) := by
  rw [mul_sum]
  exact sum_congr rfl fun k _ => lift_step W V hr a k h

theorem lifted_score (W A u : ℕ → ℝ) {d Q r : ℕ} (hr : r < Q)
    (agree : ∀ i < d, A i = u i) (signs : ∀ i < d, u i = 1 ∨ u i = -1) :
    (∑ k ∈ range d, word W (word A (flip u d) (d+1)) Q
      ((d-1)*Q+r+k*(Q*d))) = W r * d := by
  rw [lift_sum _ _ hr,complete_score A u agree signs]

/-- Spectral equality survives concatenation with another such pair. -/
theorem propagate (A B w v : ℕ → ℝ) (Q d : ℕ)
    (low : ∀ z : ℂ, ‖z‖ = 1 → ‖poly A Q z‖ ^ 2 = ‖poly B Q z‖ ^ 2)
    (high : ∀ z : ℂ, ‖z‖ = 1 → ‖poly w d z‖ ^ 2 = ‖poly v d z‖ ^ 2)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖poly (word A w Q) (d*Q) z‖ ^ 2 = ‖poly (word B v Q) (d*Q) z‖ ^ 2 := by
  rw [factor,factor,norm_mul,norm_mul,mul_pow,mul_pow,low z hz,
    high (z^Q) (by rw [norm_pow,hz,one_pow])]

/-- In either reflected part the sum of the two indices is fixed at n.
Identify an unordered pair by its smaller member. -/
def tag (n i : ℕ) := min i (n-i)

theorem distinct_pairs {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hne : tag n i ≠ tag n j) :
    i ≠ j ∧ i ≠ n-j ∧ n-i ≠ j ∧ n-i ≠ n-j := by
  unfold tag at hne
  omega

theorem one_square (s : Finset ℕ) (n : ℕ) :
    (s.filter (fun i => i = n-i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  omega

theorem tag_count (s : Finset ℕ) (n : ℕ) (hs : ∀ i ∈ s, i ≤ n) (a : ℕ) :
    (s.filter (fun i => tag n i = a)).card ≤ 2 := by
  have h : s.filter (fun i => tag n i = a) ⊆ {a,n-a} := by
    intro i hi
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    have le := hs i hi
    unfold tag at eq
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

theorem squared_weights (s : Finset ℕ) (n : ℕ) (hs : ∀ i ∈ s, i ≤ n) :
    ∑ a ∈ s.image (tag n), (s.filter (fun i => tag n i = a)).card ^ 2 ≤ 2 * s.card := by
  conv_rhs => rw [card_eq_sum_card_image (tag n) s, mul_sum]
  apply sum_le_sum
  intro a _
  rw [sq]
  exact Nat.mul_le_mul_right _ (tag_count s n hs a)

/-- The carry identity for the tail of a word is taken as a hypothesis.
The passage to limiting correlations is a separate argument. -/
def Carry (r s p : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ m b : ℕ, b < N → r (m*N+b) = p b*s m + p (N-b)*s (m+1)

theorem through_zero {r s p : ℕ → ℝ} {N : ℕ} (h : Carry r s p N)
    (hn : 0 < N) (h0 : p 0 = 1) (hN : p N = 0) (m : ℕ) : r (m*N) = s m := by
  simpa only [Nat.add_zero,Nat.sub_zero,h0,hN,one_mul,zero_mul,add_zero] using h m 0 hn

theorem full_period {r s t p u : ℕ → ℝ} {d : ℕ}
    (hr : Carry r s p (d+1)) (hs : Carry s t u d) (hd : 0 < d)
    (p0 : p 0 = 1) (pN : p (d+1) = 0) (u0 : u 0 = 1) (uN : u d = 0)
    (i : ℕ) : r (i*(d+1)*d) = t i := by
  rw [show i*(d+1)*d = i*d*(d+1) by ring,
    through_zero hr (by omega) p0 pN,through_zero hs hd u0 uN]

theorem carry_index (d i v : ℕ) (h : 1 ≤ v) (hv : v ≤ d) :
    (i*(d+1)+v)*d = (i*d+v-1)*(d+1)+(d+1-v) := by
  have ho : d+1 ≤ (i*d+v)*(d+1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul,Nat.one_mul, Nat.add_mul (i*d) v,
    show i*d*(d+1)=i*(d+1)*d by ring,Nat.mul_add v,Nat.mul_one,
    Nat.add_mul (i*(d+1)) v]
  rw [Nat.add_mul (i*d) v, Nat.mul_add v, Nat.mul_one,
    show i*d*(d+1)=i*(d+1)*d by ring] at ho
  omega

theorem through_both {r s p : ℕ → ℝ} {d : ℕ} (h : Carry r s p (d+1))
    (i v : ℕ) (hl : 1 ≤ v) (hu : v ≤ d) :
    r ((i*(d+1)+v)*d) =
      p (d+1-v)*s (i*d+v-1) + p v*s (i*d+v) := by
  rw [carry_index d i v hl hu,h _ _ (by omega : d+1-v < d+1),
    show d+1-(d+1-v)=v by omega, Nat.sub_add_cancel (by omega : 1 ≤ i*d+v)]

theorem edge_bound {r s p : ℕ → ℝ} {d : ℕ} (h : Carry r s p (d+1))
    {e : ℝ} (he : 0 ≤ e) (hp : ∀ b, 1 ≤ b → b ≤ d → |p b| ≤ e)
    (last : |p d| ≤ e^2) (one : ∀ b, |s b| ≤ 1)
    (small : ∀ i k : ℕ, 0 < k → k < d → |s (i*d+k)| ≤ 2*e)
    (i v : ℕ) (hl : 1 ≤ v) (hu : v ≤ d) :
    |r ((i*(d+1)+v)*d)| ≤ 4*e^2 := by
  rw [through_both h i v hl hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 4*e^2=e*(2*e)+e*(2*e) by ring]
  have b (j : ℕ) : |p d| * |s j| ≤ e * (2*e) := by
    have aux := mul_le_mul last (one j) (abs_nonneg _) (sq_nonneg e)
    nlinarith
  apply add_le_add
  · by_cases h1 : v = 1
    · rw [show d+1-v=d by omega]
      exact b _
    · rw [show i*d+v-1=i*d+(v-1) by omega]
      exact mul_le_mul (hp _ (by omega) (by omega))
        (small _ _ (by omega) (by omega)) (abs_nonneg _) he
  · by_cases h2 : v = d
    · rw [h2]
      exact b _
    · exact mul_le_mul (hp _ hl hu) (small _ _ hl (by omega)) (abs_nonneg _) he

#print axioms through_zero
#print axioms full_period
#print axioms carry_index
#print axioms through_both
#print axioms edge_bound
#print axioms nearby_row
#print axioms lift_step
#print axioms lift_sum
#print axioms lifted_score
#print axioms propagate
#print axioms distinct_pairs
#print axioms one_square
#print axioms tag_count
#print axioms squared_weights
#print axioms reflected
#print axioms equal_energy
#print axioms digit
#print axioms split_terms
#print axioms factor
#print axioms word_energy
#print axioms left_reading
#print axioms right_reading
#print axioms inside
#print axioms constant_row
#print axioms complete_score
end ReverseRows
