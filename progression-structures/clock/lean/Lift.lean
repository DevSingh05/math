import Mathlib.Tactic

/-! Lifting progression bounds through equally long signed tiles.
Sites and indices are numbered from zero. The convention for length
zero permits empty residue classes when the row is short. -/
namespace MultiplierLift

open Finset

def score (x : ℕ → ℤ) (a d l : ℕ) : ℤ := ∑ j ∈ range l, x (a+d*j)

def cap (x : ℕ → ℤ) (N d : ℕ) (D : ℤ) : Prop :=
  ∀ a l : ℕ, (∀ j < l, a+d*j < N) → |score x a d l| ≤ D

def liftWord (w v : ℕ → ℤ) (m i : ℕ) : ℤ := w (i%m) * v (i/m)

def sublength (l k r : ℕ) := (l+k-1-r)/k

theorem sublength_iff {l k r j : ℕ} (hk : 0 < k) :
    j < sublength l k r ↔ r+k*j < l := by
  unfold sublength
  rw [Nat.lt_div_iff_mul_lt hk, Nat.mul_comm j]
  omega

theorem split (x : ℕ → ℤ) (l k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range l, x i =
      ∑ r ∈ range k, ∑ j ∈ range (sublength l k r), x (r+k*j) := by
  rw [← sum_fiberwise_of_maps_to (s := range l) (t := range k) (g := fun i => i%k)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hk)) x]
  refine sum_congr rfl fun r hr => ?_
  symm
  refine sum_bij' (fun j _ => r+k*j) (fun i _ => i/k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((sublength_iff hk).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hr)]⟩
  · intro i hi
    obtain ⟨hi,t⟩ := mem_filter.mp hi
    apply mem_range.mpr
    rw [sublength_iff hk, ← t, Nat.mod_add_div]
    exact mem_range.mp hi
  · intro j _
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (mem_range.mp hr), zero_add]
  · intro i hi
    rw [← (mem_filter.mp hi).2,Nat.mod_add_div]
  · intros
    rfl

theorem strides (m d : ℕ) : d*(m / m.gcd d) = m*(d / m.gcd d) := by
  calc
    _ = (d / m.gcd d) * m.gcd d * (m / m.gcd d) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    _ = (m / m.gcd d * m.gcd d) * (d / m.gcd d) := by ring
    _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem stride_pos {m : ℕ} (d : ℕ) (hm : 0 < m) :
    0 < m / m.gcd d :=
  Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m d)) (Nat.gcd_pos_of_pos_left _ hm)

theorem indices {m k d t : ℕ} (h : d*k=m*t) (a r j : ℕ) :
    a+d*(r+k*j)=a+d*r+m*(t*j) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, h,Nat.mul_assoc m]

theorem low {m k d t : ℕ} (h : d*k=m*t) (a r j : ℕ) :
    (a+d*(r+k*j))%m=(a+d*r)%m := by
  rw [indices h,Nat.add_mul_mod_self_left]

theorem high {m k d t : ℕ} (h : d*k=m*t) (hm : 0 < m) (a r j : ℕ) :
    (a+d*(r+k*j))/m=(a+d*r)/m+t*j := by
  rw [indices h,Nat.add_mul_div_left _ _ hm]

theorem subrow (w v : ℕ → ℤ) {m k d t : ℕ} (h : d*k=m*t)
    (hm : 0 < m) (a r l : ℕ) :
    ∑ j ∈ range l, liftWord w v m (a+d*(r+k*j)) =
      w ((a+d*r)%m) * score v ((a+d*r)/m) t l := by
  simp only [score, liftWord, low h, high h hm, mul_sum]

theorem finite_bound (w v : ℕ → ℤ) {m n k d t : ℕ} {D : ℤ}
    (hw : ∀ i < m, |w i| = 1) (hm : 0 < m) (hk : 0 < k)
    (h : d*k=m*t) (hv : cap v n t D) :
    cap (liftWord w v m) (m*n) d (k*D) := by
  intro a l inside
  unfold score
  rw [split _ _ k hk]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _r ∈ range k, D := by
      refine sum_le_sum fun r _ => ?_
      rw [subrow w v h hm, abs_mul, hw _ (Nat.mod_lt _ hm), one_mul]
      apply hv
      intro j hj
      rw [← high h hm, Nat.div_lt_iff_lt_mul hm, Nat.mul_comm n]
      exact inside _ ((sublength_iff hk).mp hj)
    _ = _ := by simp

theorem gcd_bound (w v : ℕ → ℤ) {m n d : ℕ} {D : ℤ}
    (hw : ∀ i < m, |w i| = 1) (hm : 0 < m)
    (hv : cap v n (d / m.gcd d) D) :
    cap (liftWord w v m) (m*n) d ((m / m.gcd d : ℕ)*D) :=
  finite_bound w v hw hm (stride_pos d hm) (strides m d) hv

theorem score_add (x : ℕ → ℤ) (a d i j : ℕ) :
    score x a d (i+j)=score x a d i+score x (a+d*i) d j := by
  simp only [score,sum_range_add, Nat.mul_add,Nat.add_assoc]

theorem opposite (x : ℕ → ℤ) {N d : ℕ} (hd : d ∣ N) (r : ℕ) :
    (∑ j ∈ range N, if j % d = r then x j else 0) +
    (∑ j ∈ range N, if (N+j) % d = r then -x j else 0) = 0 := by
  rw [← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.add_comm (d*k), Nat.add_mul_mod_self_left]
  split_ifs <;> simp

#print axioms sublength_iff
#print axioms split
#print axioms strides
#print axioms stride_pos
#print axioms indices
#print axioms low
#print axioms high
#print axioms subrow
#print axioms finite_bound
#print axioms gcd_bound
#print axioms score_add
#print axioms opposite

/-- Consecutive pairs (x, -x) with a freely chosen orientation
for each pair. Only the sites below N of x matter. -/
def paired (x z : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ b : ℕ, ∃ s : ℤ, |s|=1 ∧ ∀ j < N,
      z (2*N*b+j)=s*x j ∧ z (2*N*b+N+j)= -(s*x j)

theorem copy (x z : ℕ → ℤ) {N d a u l : ℕ} {s : ℤ}
    (h : ∀ j < N, z (a+j)=s*x j) (hr : ∀ j < l, u+d*j < N) :
    score z (a+u) d l = s*score x u d l := by
  unfold score
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.add_assoc,h _ (hr j (mem_range.mp hj))]

theorem below {r d N q j : ℕ} (hr : r < d) (length : N = d*q)
    (hj : j < q) : r+d*j < N := by
  have h : d*(j+1) ≤ d*q := Nat.mul_le_mul_left d hj
  rw [Nat.mul_add,mul_one] at h
  omega

theorem pair_zero (x z : ℕ → ℤ) {r d N q : ℕ} (hr : r < d)
    (length : N = d*q) (hz : paired x z N) (b : ℕ) :
    score z (2*N*b+r) d (q+q) = 0 := by
  obtain ⟨s,_,hs⟩ := hz b
  have ha : ∀ j < q, r+d*j < N := fun _ hj => below hr length hj
  have h1 : ∀ j < N, z (2*N*b+j)=s*x j := fun j hj => (hs j hj).1
  have h2 : ∀ j < N, z (2*N*b+N+j)=(-s)*x j :=
    fun j hj => (hs j hj).2.trans (neg_mul s (x j)).symm
  have he : 2*N*b+r+d*q = 2*N*b+N+r := by omega
  rw [score_add, he, copy x z h1 ha, copy x z h2 ha, neg_mul, add_neg_cancel]

theorem pair_front (x z : ℕ → ℤ) {r d N q l : ℕ} {D : ℤ}
    (hr : r < d) (length : N = d*q) (hz : paired x z N) (hc : cap x N d D)
    (b : ℕ) (hl : l ≤ q+q) : |score z (2*N*b+r) d l| ≤ D := by
  obtain ⟨s,hsg,hs⟩ := hz b
  by_cases hle : l ≤ q
  · have h1 : ∀ j < N, z (2*N*b+j)=s*x j := fun j hj => (hs j hj).1
    have ha : ∀ j < l, r+d*j < N := fun _ hj => below hr length (hj.trans_le hle)
    rw [copy x z h1 ha,abs_mul,hsg,one_mul]
    exact hc _ _ ha
  have h2 : ∀ j < N, z (2*N*b+N+j)=(-s)*x j :=
    fun j hj => (hs j hj).2.trans (neg_mul s (x j)).symm
  have ha : ∀ j < q+q-l, r+d*(l-q)+d*j < N := by
    intro j hj
    rw [Nat.add_assoc, ← Nat.mul_add]
    exact below hr length (by omega)
  have ht : d*l = d*(l-q)+d*q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : q ≤ l)]
  have he : 2*N*b+r+d*l = 2*N*b+N+(r+d*(l-q)) := by omega
  have e := score_add z (2*N*b+r) d l (q+q-l)
  rw [Nat.add_sub_of_le hl, pair_zero x z hr length hz b, he, copy x z h2 ha,
      neg_mul, ← sub_eq_add_neg] at e
  rw [sub_eq_zero.mp e.symm, abs_mul,hsg,one_mul]
  exact hc _ _ ha

theorem pair_start (x z : ℕ → ℤ) {r d N q : ℕ} {D : ℤ}
    (hr : r < d) (hq : 0 < q) (length : N = d*q)
    (hz : paired x z N) (hc : cap x N d D) (b l : ℕ) :
    |score z (2*N*b+r) d l| ≤ D := by
  induction l using Nat.strong_induction_on generalizing b with
  | h l ih =>
    by_cases hl : l ≤ q+q
    · exact pair_front x z hr length hz hc b hl
    have e := score_add z (2*N*b+r) d (q+q) (l-(q+q))
    have he : 2*N*b+r+d*(q+q) = 2*N*(b+1)+r := by
      rw [length]
      ring
    rw [Nat.add_sub_of_le (by omega : q+q ≤ l),pair_zero x z hr length hz b,
        zero_add,he] at e
    rw [e]
    exact ih _ (by omega) _

theorem pair_everywhere (x z : ℕ → ℤ) {d N : ℕ} {D : ℤ}
    (hd : 0 < d) (hn : 0 < N) (dv : d ∣ N)
    (hz : paired x z N) (hc : cap x N d D) (a l : ℕ) :
    |score z a d l| ≤ 2*D := by
  obtain ⟨q, hq⟩ := dv
  have qp : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < d*q)
  have bd (i : ℕ) : |score z (a%d) d i| ≤ D := by
    simpa using pair_start x z (Nat.mod_lt a hd) qp hq hz hc 0 i
  have e := score_add z (a%d) d (a/d) l
  rw [Nat.mod_add_div] at e
  rw [show score z a d l = score z (a%d) d (a/d+l) - score z (a%d) d (a/d)
      from by omega]
  exact (abs_sub _ _).trans (by linarith [bd (a/d+l),bd (a/d)])

theorem stride_divides {m n d : ℕ} (h : d / m.gcd d ∣ n) : d ∣ m*n := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨m / m.gcd d * q, by rw [← Nat.mul_assoc,←strides, Nat.mul_assoc]⟩

/-- The full step-d bound in an arbitrary concatenation of signed
pairs obtained by negating the entire length-mn product word. -/
theorem paired_lift (w v z : ℕ → ℤ) {m n d : ℕ} {D : ℤ}
    (hw : ∀ i < m, |w i| = 1) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hv : cap v n (d / m.gcd d) D) (hdiv : d / m.gcd d ∣ n)
    (hz : paired (liftWord w v m) z (m*n)) (a l : ℕ) :
    |score z a d l| ≤ 2*((m / m.gcd d : ℕ)*D) :=
  pair_everywhere (liftWord w v m) z hd (Nat.mul_pos hm hn) (stride_divides hdiv)
    hz (gcd_bound w v hw hm hv) a l

#print axioms copy
#print axioms below
#print axioms pair_zero
#print axioms pair_front
#print axioms pair_start
#print axioms pair_everywhere
#print axioms stride_divides
#print axioms paired_lift
end MultiplierLift
