import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Cancellation from extremal prefix widths on two labels

The words are lists of integer samples, already taken at a common spacing.
The final theorem `cancellation` takes a sign sequence with finite discrepancies
and a family of nonempty sampled words occurring in it. It assumes growth
and the decomposition of higher words into lower words.
-/

namespace Towers.Width

abbrev Word := List ℤ

/-- The empty and full prefixes count as visits. -/
def Visits (w : Word) (x : ℤ) : Prop :=
  ∃ l r : Word, w = l ++ r ∧ l.sum = x

def Contains (w u : Word) : Prop := ∃ l r : Word, w = l ++ u ++ r

def Bounded (w : Word) (d : ℕ) : Prop :=
  ∀ x y : ℤ, Visits w x → Visits w y → y - x ≤ (d : ℤ)

def Spans (w : Word) (r : ℕ) (x : ℤ) : Prop :=
  Visits w x ∧ Visits w (x + (r : ℤ))

theorem append_visit {u : Word} {x : ℤ} (h : Visits u x) (l r : Word) :
    Visits (l ++ u ++ r) (l.sum + x) := by
  obtain ⟨v, w, rfl, rfl⟩ := h
  exact ⟨l ++ v, w ++ r, by simp, List.sum_append⟩

theorem append_span {u : Word} {x : ℤ} {d : ℕ} (h : Spans u d x) (l r : Word) :
    Spans (l ++ u ++ r) d (l.sum + x) := by
  exact ⟨append_visit h.1 l r, by rw [add_assoc]; exact append_visit h.2 l r⟩

theorem same_bottom {w : Word} {x y : ℤ} {d : ℕ} (h : Bounded w d)
    (hx : Spans w d x) (hy : Spans w d y) : x = y := by
  have h₁ := h _ _ hx.1 hy.2
  have h₂ := h _ _ hy.1 hx.2
  omega

theorem adjacent {w u v : Word} {x y : ℤ} {d : ℕ} (h : Bounded w d)
    (hx : Spans u d x) (hy : Spans v d y) (hc : Contains w (u ++ v)) :
    y = x - u.sum := by
  obtain ⟨l,r,rfl⟩ := hc
  have ha : Spans (l ++ (u ++ v) ++ r) d (l.sum + x) := by
    simpa only [List.append_assoc] using append_span hx l (v ++ r)
  have hb : Spans (l ++ (u ++ v) ++ r) d ((l ++ u).sum + y) := by
    simpa only [List.append_assoc] using append_span hy (l ++ u) r
  have hh := same_bottom h ha hb
  rw [List.sum_append] at hh
  omega

theorem binary_cases (u v t : Bool) (hne : u ≠ v) : t = u ∨ t = v := by
  cases u <;> cases v <;> cases t <;> simp_all

/-- A path with unequal second and fourth labels forces a branch.
The fifth label gives a successor for both possible labels. -/
theorem branch (x s : Bool → ℤ) (a b c d e : Bool) (hne : b ≠ d)
    (hab : x b = x a - s a) (hbc : x c = x b - s b)
    (hcd : x d = x c - s c) (hde : x e = x d - s d) : ∀ i, s i = 0 := by
  have eq : x b = x d ∨ x b = x c ∧ b ≠ c := by
    by_cases hc : b = c
    · subst c
      exact Or.inl (hbc.trans hcd.symm)
    rcases binary_cases b c a hc with rfl | rfl
    · exact Or.inr ⟨hab.trans hbc.symm, hc⟩
    · exact Or.inl (hab.trans hcd.symm)
  have const : ∀ i, x i = x b := by
    intro i
    rcases eq with h | ⟨h,h'⟩
    · rcases binary_cases b d i hne with rfl | rfl <;> omega
    · rcases binary_cases b c i h' with rfl | rfl <;> omega
  have h₁ := const c
  have h₂ := const d
  have h₃ := const e
  intro i
  rcases binary_cases b d i hne with rfl | rfl <;> omega

theorem five_tiles {w : Word} {r : ℕ} (hw : Bounded w r)
    (u : Bool → Word) (x : Bool → ℤ) (hx : ∀ i, Spans (u i) r (x i))
    (a b c d e : Bool) (hne : b ≠ d)
    (hc : Contains w (u a ++ u b ++ u c ++ u d ++ u e)) : ∀ i, (u i).sum = 0 := by
  obtain ⟨l,t,rfl⟩ := hc
  apply branch x (fun i => (u i).sum) a b c d e hne
  · exact adjacent hw (hx a) (hx b) ⟨l, u c ++ u d ++ u e ++ t, by simp⟩
  · exact adjacent hw (hx b) (hx c) ⟨l ++ u a, u d ++ u e ++ t, by simp⟩
  · exact adjacent hw (hx c) (hx d) ⟨l ++ u a ++ u b, u e ++ t, by simp⟩
  · exact adjacent hw (hx d) (hx e) ⟨l ++ u a ++ u b ++ u c, t, by simp⟩

theorem max_span (W : ℕ → Bool → Word) (d : ℕ) (hb : ∀ n i, Bounded (W n i) d) :
    ∃ r, (∀ n i, Bounded (W n i) r) ∧ ∃ n i x, Spans (W n i) r x := by
  classical
  let P : ℕ → Prop := fun r => ∃ n i x, Spans (W n i) r x
  have hz : P 0 := by
    have h : Visits (W 0 false) 0 := ⟨[], W 0 false, rfl, rfl⟩
    exact ⟨0,false,0,h,by simpa using h⟩
  refine ⟨Nat.findGreatest P d, ?_, Nat.findGreatest_spec (Nat.zero_le d) hz⟩
  intro n i x y hx hy
  have hd := hb n i x y hx hy
  by_cases hxy : x ≤ y
  · have h : P (y - x).toNat := ⟨n,i,x,hx,by rw [show x + ((y - x).toNat : ℤ) = y by omega]; exact hy⟩
    have hm := Nat.le_findGreatest (show (y - x).toNat ≤ d by omega) h
    omega
  · omega

/-- Any later concatenation of zero-sum tiles has sum zero. -/
theorem extend (u : Bool → Word) (hz : ∀ i, (u i).sum = 0) (p : List Bool) :
    (p.flatMap u).sum = 0 := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.flatMap_cons, List.sum_append, hz, ih, add_zero]

/-- A fixed common spacing is understood throughout.
* `hb` bounds the range of prefix sums in the family.
* `hmix` supplies a later level containing a chosen tile in both words.
* `hpath` supplies one subpath breaking interior period two, at each level.
* `hbuild` supplies the label decomposition at each higher level. -/
theorem eventual_zero (W : ℕ → Bool → Word) (d : ℕ) (hb : ∀ n i, Bounded (W n i) d)
    (hmix : ∀ n i, ∃ h, n < h ∧ ∀ j, Contains (W h j) (W n i))
    (hpath : ∀ h, ∃ m j a b c f e, h < m ∧ b ≠ f ∧
      Contains (W m j) (W h a ++ W h b ++ W h c ++ W h f ++ W h e))
    (hbuild : ∀ h m, h ≤ m → ∀ j, ∃ p : List Bool, W m j = p.flatMap (W h)) :
    ∃ h, ∀ m, h ≤ m → ∀ j, (W m j).sum = 0 := by
  obtain ⟨r,hr,n,i,x,hx⟩ := max_span W d hb
  obtain ⟨h,_,hh⟩ := hmix n i
  have hs : ∀ j, ∃ y, Spans (W h j) r y := by
    intro j
    obtain ⟨l,t,he⟩ := hh j
    rw [he]
    exact ⟨_, append_span hx l t⟩
  choose y hy using hs
  obtain ⟨m,j,a,b,c,f,e,_,hne,hc⟩ := hpath h
  have hz := five_tiles (hr m j) (W h) y hy a b c f e hne hc
  refine ⟨h,?_⟩
  intro u hu k
  obtain ⟨p,hp⟩ := hbuild h u hu k
  rw [hp]
  exact extend (W h) hz p


/-- A factor long enough to exhibit both labels and a branch. -/
def Bend (w : Word) (u : Bool → Word) : Prop :=
  ∃ a b c d e, b ≠ d ∧ Contains w (u a ++ u b ++ u c ++ u d ++ u e)

def repeats (block : Word) : ℕ → Word
  | 0 => []
  | k + 1 => block ++ repeats block k

theorem bend_left {w : Word} {u : Bool → Word} (l : Word) (h : Bend w u) :
    Bend (l ++ w) u := by
  obtain ⟨a,b,c,d,e,hne,p,t,rfl⟩ := h
  exact ⟨a,b,c,d,e,hne,l ++ p,t,by simp⟩

theorem bend_both {w : Word} {u : Bool → Word} (h : Bend w u) (i : Bool) :
    Contains w (u i) := by
  obtain ⟨a,b,c,d,e,hne,l,t,rfl⟩ := h
  rcases binary_cases b d i hne with rfl | rfl
  · exact ⟨l ++ u a, u c ++ u d ++ u e ++ t, by simp⟩
  · exact ⟨l ++ u a ++ u b ++ u c, u e ++ t, by simp⟩

/-- Without a bend, the interior is periodic with period two. -/
theorem periodic_interior (u : Bool → Word) (k : ℕ) (a b c : Bool) (p : List Bool)
    (hp : 2*k + 1 ≤ p.length) :
    Bend ((a::b::c::p).flatMap u) u ∨
    ∃ t, (a::b::c::p).flatMap u = u a ++ repeats (u b ++ u c) k ++ t := by
  induction k generalizing a p with
  | zero => exact Or.inr ⟨(b::c::p).flatMap u, by simp [repeats]⟩
  | succ k ih =>
    obtain _ | ⟨d,p⟩ := p
    · simp at hp
    obtain _ | ⟨e,p⟩ := p
    · simp at hp
    obtain _ | ⟨f,p⟩ := p
    · simp at hp; omega
    by_cases hd : b = d
    · subst d
      by_cases he : c = e
      · subst e
        rcases ih c (f::p) (by simp at hp ⊢; omega) with h | ⟨t,ht⟩
        · left
          rw [List.flatMap_cons, List.flatMap_cons]
          exact bend_left _ (bend_left _ h)
        · right
          refine ⟨t,?_⟩
          rw [List.flatMap_cons, List.flatMap_cons, ht]
          simp only [repeats,List.append_assoc]
      · left
        rw [List.flatMap_cons]
        exact bend_left _ ⟨b,c,b,e,f,he,[],p.flatMap u,by simp⟩
    · exact Or.inl ⟨a,b,c,d,e,hd,[],(f::p).flatMap u,by simp⟩

/-- The forbidden powers need only be tested on the four pairs of tiles. -/
theorem long_bend (u : Bool → Word) (k : ℕ) (p : List Bool)
    (hp : 2*k + 4 ≤ p.length)
    (hpow : ∀ b c, ¬ Contains (p.flatMap u) (repeats (u b ++ u c) k)) :
    Bend (p.flatMap u) u := by
  obtain _ | ⟨a,p⟩ := p
  · simp at hp
  obtain _ | ⟨b,p⟩ := p
  · simp at hp
  obtain _ | ⟨c,p⟩ := p
  · simp at hp
  rcases periodic_interior u k a b c p (by simp at hp ⊢; omega) with h | ⟨t,ht⟩
  · exact h
  · exact (hpow b c ⟨u a,t,ht⟩).elim

theorem length_bound (u : Bool → Word) (p : List Bool) :
    (p.flatMap u).length ≤ p.length * ((u false).length + (u true).length) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    cases a <;> omega

/-- Growth and bounded powers supply the finite witnesses of `eventual_zero`.
A repeated nonempty block of length L in the samples gives an arithmetic
progression of one sign at spacing L times the original sample spacing. -/
theorem from_bounded_powers (W : ℕ → Bool → Word) (d : ℕ)
    (hb : ∀ n i, Bounded (W n i) d)
    (hgrow : ∀ n L, ∃ m, n < m ∧ ∀ j, L < (W m j).length)
    (hpow : ∀ h, ∃ k, ∀ m j a b, ¬ Contains (W m j) (repeats (W h a ++ W h b) k))
    (hbuild : ∀ h m, h ≤ m → ∀ j, ∃ p : List Bool, W m j = p.flatMap (W h)) :
    ∃ h, ∀ m, h ≤ m → ∀ j, (W m j).sum = 0 := by
  have rich : ∀ h, ∃ m, h < m ∧ ∀ j, Bend (W m j) (W h) := by
    intro h
    obtain ⟨k,hk⟩ := hpow h
    let L := (W h false).length + (W h true).length
    obtain ⟨m,hm,hl⟩ := hgrow h ((2*k+4)*L)
    refine ⟨m,hm,?_⟩
    intro j
    obtain ⟨p,hp⟩ := hbuild h m hm.le j
    have hlen := hl j
    have hav := hk m j
    rw [hp] at hlen hav ⊢
    apply long_bend _ k p _ hav
    by_contra! hs
    exact (Nat.not_le_of_gt hlen) ((length_bound (W h) p).trans (Nat.mul_le_mul_right L hs.le))
  apply eventual_zero W d hb _ _ hbuild
  · intro n i
    obtain ⟨m,hm,hj⟩ := rich n
    exact ⟨m,hm,fun j => bend_both (hj j) i⟩
  · intro h
    obtain ⟨m,hm,hj⟩ := rich h
    obtain ⟨a,b,c,f,e,hn,hc⟩ := hj false
    exact ⟨m,false,a,b,c,f,e,hm,hn,hc⟩

/-- The signs of a progression read in increasing order. -/
def readAP (x : ℕ → ℤ) (q : ℕ) (a : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => x a :: readAP x q (a+q) n

def Occurs (x : ℕ → ℤ) (q : ℕ) (w : Word) : Prop :=
  ∃ a, w = readAP x q a w.length

def Cap (x : ℕ → ℤ) (D : ℕ → ℕ) : Prop :=
  ∀ q, 0 < q → ∀ a n, (readAP x q a n).sum.natAbs ≤ D q

theorem read_add (x : ℕ → ℤ) (q a m n : ℕ) :
    readAP x q a (m+n) = readAP x q a m ++ readAP x q (a+m*q) n := by
  induction m generalizing a with
  | zero => simp [readAP]
  | succ m ih =>
    rw [Nat.succ_add, readAP, ih, readAP, List.cons_append, Nat.succ_mul]
    rw [show a + q + m*q = a + (m*q + q) by omega]

theorem read_split {x : ℕ → ℤ} {q a : ℕ} {u v : Word}
    (h : u ++ v = readAP x q a (u.length + v.length)) :
    u = readAP x q a u.length ∧ v = readAP x q (a+u.length*q) v.length := by
  induction u generalizing a with
  | nil => simpa [readAP] using h
  | cons z w ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add, readAP, List.cons.injEq] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    rw [List.length_cons, readAP, List.cons.injEq, Nat.succ_mul,
      show a + (w.length*q + q) = a+q+w.length*q by omega]
    exact ⟨⟨h.1,h₁⟩,h₂⟩

theorem subword {x : ℕ → ℤ} {q : ℕ} {w u : Word}
    (hw : Occurs x q w) (hu : Contains w u) : Occurs x q u := by
  obtain ⟨l,t,rfl⟩ := hu
  obtain ⟨a,h⟩ := hw
  rw [List.length_append] at h
  have h' := (read_split h).1
  rw [List.length_append] at h'
  exact ⟨_,(read_split h').2⟩

theorem diff_bound {x : ℕ → ℤ} {D : ℕ → ℕ} {q : ℕ} (hd : Cap x D)
    (hq : 0 < q) (a m n : ℕ) (hmn : m ≤ n) :
    ((readAP x q a n).sum - (readAP x q a m).sum).natAbs ≤ D q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [read_add, List.sum_append, add_sub_cancel_left]
  exact hd q hq _ _

theorem range_bound {x : ℕ → ℤ} {D : ℕ → ℕ} {q : ℕ} (hd : Cap x D)
    (hq : 0 < q) {w : Word} (hw : Occurs x q w) : Bounded w (D q) := by
  obtain ⟨a,ha⟩ := hw
  have hp : ∀ z, Visits w z → ∃ n, z = (readAP x q a n).sum := by
    rintro z ⟨l,t,he,rfl⟩
    rw [he, List.length_append] at ha
    exact ⟨_,congrArg List.sum (read_split ha).1⟩
  intro y z hy hz
  obtain ⟨m,rfl⟩ := hp y hy
  obtain ⟨n,rfl⟩ := hp z hz
  rcases Nat.le_total m n with hm | hn
  · have hh := diff_bound hd hq a m n hm
    omega
  · have hh := diff_bound hd hq a n m hn
    omega

/-- Reading the first sample in each copy gives a progression of one sign. -/
theorem first_copies {x : ℕ → ℤ} {z : ℤ} {t : Word} {q : ℕ} (a k : ℕ)
    (he : repeats (z::t) k = readAP x q a (repeats (z::t) k).length) :
    (readAP x ((z::t).length*q) a k).sum = (k:ℤ)*z := by
  induction k generalizing a with
  | zero => simp [readAP]
  | succ k ih =>
    rw [repeats, List.length_append] at he
    obtain ⟨hp,ht⟩ := read_split he
    rw [List.length_cons, readAP, List.cons.injEq] at hp
    rw [readAP, List.sum_cons, ih _ ht, ← hp.1, Int.natCast_succ, Int.add_mul, Int.one_mul, add_comm]

theorem power_bound {x : ℕ → ℤ} {D : ℕ → ℕ} {q k : ℕ} {w : Word}
    (hs : ∀ i, (x i).natAbs = 1) (hd : Cap x D) (hq : 0 < q)
    (hw : w ≠ []) (ho : Occurs x q (repeats w k)) :
    k ≤ D (w.length*q) := by
  obtain ⟨a,he⟩ := ho
  cases w with
  | nil => contradiction
  | cons z t =>
    cases k with
    | zero => omega
    | succ k =>
      have hh := hd ((z::t).length*q) (Nat.mul_pos (by simp) hq) a (k+1)
      rw [first_copies a (k+1) he, Int.natAbs_mul, Int.natAbs_natCast] at hh
      rw [repeats, List.cons_append, List.length_cons, readAP, List.cons.injEq] at he
      rw [he.1,hs,mul_one] at hh
      exact hh

/-- Eventual cancellation at any fixed sample spacing, for an actual infinite
signing with finite discrepancy at every positive step. The remaining inputs
record the nonempty sampled words, their occurrences, growth and tilings. -/
theorem cancellation (x : ℕ → ℤ) (D : ℕ → ℕ) (q : ℕ) (hq : 0 < q)
    (hs : ∀ i, (x i).natAbs = 1) (hd : Cap x D)
    (W : ℕ → Bool → Word) (hw : ∀ n i, W n i ≠ [])
    (ho : ∀ n i, Occurs x q (W n i))
    (hgrow : ∀ n L, ∃ m, n < m ∧ ∀ j, L < (W m j).length)
    (hbuild : ∀ h m, h ≤ m → ∀ j, ∃ p : List Bool, W m j = p.flatMap (W h)) :
    ∃ h, ∀ m, h ≤ m → ∀ j, (W m j).sum = 0 := by
  apply from_bounded_powers W (D q) (fun n i => range_bound hd hq (ho n i)) hgrow _ hbuild
  intro h
  let bound := fun a b => D ((W h a ++ W h b).length*q)
  let k := bound false false + bound false true + bound true false + bound true true + 1
  refine ⟨k,?_⟩
  intro m j a b hc
  have hne : W h a ++ W h b ≠ [] := by simp [hw h a]
  have hh : k ≤ bound a b := power_bound hs hd hq hne (subword (ho m j) hc)
  unfold k at hh
  cases a <;> cases b <;> omega
end Towers.Width

#print axioms Towers.Width.append_visit
#print axioms Towers.Width.append_span
#print axioms Towers.Width.same_bottom
#print axioms Towers.Width.adjacent
#print axioms Towers.Width.binary_cases
#print axioms Towers.Width.branch
#print axioms Towers.Width.five_tiles
#print axioms Towers.Width.max_span
#print axioms Towers.Width.extend
#print axioms Towers.Width.eventual_zero
#print axioms Towers.Width.bend_left
#print axioms Towers.Width.bend_both
#print axioms Towers.Width.periodic_interior
#print axioms Towers.Width.long_bend
#print axioms Towers.Width.length_bound
#print axioms Towers.Width.from_bounded_powers
#print axioms Towers.Width.read_add
#print axioms Towers.Width.read_split
#print axioms Towers.Width.subword
#print axioms Towers.Width.diff_bound
#print axioms Towers.Width.range_bound
#print axioms Towers.Width.first_copies
#print axioms Towers.Width.power_bound
#print axioms Towers.Width.cancellation
