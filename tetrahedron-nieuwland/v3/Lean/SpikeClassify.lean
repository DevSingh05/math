import SpikeCoverage
noncomputable section
namespace Tetra.Spike.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def encode (v : I → I → Bool) :=
  pack (rowCode (v 0)) (rowCode (v 1)) (rowCode (v 2)) (rowCode (v 3))

theorem direct_bit (a b c d : List Nat) (x y z w : Nat)
    (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) (hw : w ∈ d) :
    (direct a b c d).testBit (pack x y z w) = true := by
  unfold direct
  simp only [bitset,marked_bit]
  exact ⟨x,hx,y,hy,z,hz,w,hw,rfl⟩

def rowType (n : Nat) : List Nat := if n=1 then singles else if n=2 then doubles else triples

theorem actual_type (v : I → Bool) (hp : 0 < rowNum v) (hq : rowNum v ≤ 3) :
    rowCode v ∈ rowType (rowNum v) := by
  rcases row_choice v hp hq with ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ <;> rw [h] <;> exact e

theorem direct_mem {a b c d : Nat} (hp : 0 < a) (hq : 0 < b) (hr : 0 < c) (hs : 0 < d)
    (sum : a+b+c+d=6) {i : Nat} (h : (direct (rowType a) (rowType b) (rowType c) (rowType d)).testBit i=true) :
    allMasks.testBit i=true := by
  let opts (a b c d : Nat) : Prop :=
      (a=3 ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (a=1 ∧ b=3 ∧ c=1 ∧ d=1) ∨
      (a=1 ∧ b=1 ∧ c=3 ∧ d=1) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=3) ∨
      (a=2 ∧ b=2 ∧ c=1 ∧ d=1) ∨
      (a=2 ∧ b=1 ∧ c=2 ∧ d=1) ∨
      (a=2 ∧ b=1 ∧ c=1 ∧ d=2) ∨
      (a=1 ∧ b=2 ∧ c=2 ∧ d=1) ∨
      (a=1 ∧ b=2 ∧ c=1 ∧ d=2) ∨
      (a=1 ∧ b=1 ∧ c=2 ∧ d=2)
  have finite : ∀ i j k l : Fin 3, i.val+1+(j.val+1)+(k.val+1)+(l.val+1)=6 →
      opts (i.val+1) (j.val+1) (k.val+1) (l.val+1) := by
    unfold opts; intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
  have choices : opts a b c d := by
    have ex : ∀ n : Nat, 0<n → n≤3 → ∃ i : Fin 3, n=i.val+1 :=
      fun n hn ht => ⟨⟨n-1,by omega⟩,by simp;omega⟩
    obtain ⟨aa,e1⟩ := ex a hp (by omega)
    obtain ⟨bb,e2⟩ := ex b hq (by omega)
    obtain ⟨cc,e3⟩ := ex c hr (by omega)
    obtain ⟨dd,e4⟩ := ex d hs (by omega)
    rw [e1,e2,e3,e4]
    exact finite aa bb cc dd (by omega)
  unfold opts at choices
  simp only [allMasks,Nat.testBit_or,Bool.or_eq_true]
  rcases choices with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; left; left; left; left; left; left; left; left; exact h
  · left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; right; exact h
  · left; left; left; left; right; exact h
  · left; left; left; right; exact h
  · left; left; right; exact h
  · left; right; exact h
  · right; exact h

theorem mask_member (v : I → I → Bool) (hp : ∀ i, 0 < rowNum (v i))
    (h6 : rowNum (v 0)+rowNum (v 1)+rowNum (v 2)+rowNum (v 3)=6) :
    allMasks.testBit (encode v) = true := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  exact direct_mem h0 h1 h2 h3 h6 (direct_bit _ _ _ _ _ _ _ _
     (actual_type _ h0 (by omega)) (actual_type _ h1 (by omega))
     (actual_type _ h2 (by omega)) (actual_type _ h3 (by omega)))

theorem split16 {a b c d : Nat} (h1 : a < 16) (h2 : c < 16) (he : a + 16*b = c + 16*d) :
    a=c ∧ b=d := by omega
theorem unpack (f g : I → Nat) (hf : ∀ i, f i < 16) (hg : ∀ i, g i < 16)
    (eq : pack (f 0) (f 1) (f 2) (f 3) = pack (g 0) (g 1) (g 2) (g 3)) :
    ∀ i, f i = g i := by
  have h (a b c d : Nat) : pack a b c d = a + 16*(b+16*(c+16*d)) := by unfold pack;ring
  rw [h,h] at eq
  obtain ⟨h0,h1⟩ := split16 (hf 0) (hg 0) eq
  obtain ⟨h1,h2⟩ := split16 (hf 1) (hg 1) h1
  obtain ⟨h2,h3⟩ := split16 (hf 2) (hg 2) h2
  intro i
  fin_cases i; exact h0; exact h1; exact h2; exact h3

theorem classify (v : I → I → Bool) (hp : ∀ i, 0 < rowNum (v i))
    (h6 : rowNum (v 0)+rowNum (v 1)+rowNum (v 2)+rowNum (v 3)=6) :
    ∃ t ∈ allCases, ∃ p q : Swap, ∀ i j, v (perm p i) (perm q j) = true ↔ allowed j (slot t i) := by
  have h := mask_member v hp h6
  rw [← same_masks] at h
  simp only [allOrbits,bitset,orbit,marked_bit,encode] at h
  obtain ⟨t,ht,p,_,q,_,he⟩ := h
  have hu := unpack (cell t p q) (fun i => rowCode (v i))
    (fun _ => mask_small _ _) (fun _ => row_small _) he
  refine ⟨t,ht,inv p,q,?_⟩
  intro i j
  have hi := hu (perm (inv p) i)
  simp only [cell,pinv] at hi
  rw [← row_bit (v (perm (inv p) i)) (perm q j),←hi,mask_bit]

def witness (s : Finset (I × I)) (i j : I) : Bool := decide ((i,j) ∈ s)
theorem witness_card (s : Finset (I × I)) :
    rowNum (witness s 0)+rowNum (witness s 1)+rowNum (witness s 2)+rowNum (witness s 3)=s.card := by
  have h : (∑ z : I × I, if z ∈ s then 1 else 0 : Nat) = s.card := by
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.card_eq_sum_ones]
  rw [Fintype.sum_prod_type] at h
  simp only [I,Fin.sum_univ_four] at h
  simpa only [rowNum,witness,decide_eq_true_eq] using h

theorem witness_pos (W : I → Row) (hw : stochastic W) (s : Finset (I × I))
    (hs : active W ⊆ s) (i : I) : 0 < rowNum (witness s i) := by
  have h : ∃ j, 0 < W i j := by
    by_contra! h
    have n := Finset.sum_nonpos (s:=Finset.univ) (fun j _ => h j)
    linarith [(hw i).2]
  obtain ⟨j,hj⟩ := h
  have p : witness s i j = true := decide_eq_true (hs (by simp [active,hj] : (i,j) ∈ active W))
  fin_cases j <;> simp [rowNum] at p ⊢ <;> rw [p] <;> simp

theorem sum_perm (p : Swap) (x : Row) : (∑ j, x (perm p j)) = ∑ j, x j := by
  cases p <;> simp [Fin.sum_univ_four,perm] <;> ring
theorem F_perm (p : Swap) (x : Row) (m : ℝ) :
    F m (fun i => x (perm p i)) = F m x := by
  cases p <;> simp [F,perm] <;> ring

theorem classify_growth {W : I → Row} {u v : Row} {m : ℝ} (hw : stochastic W)
    (hs : (active W).card ≤ 6) (hg : Spike.grows m W u v) :
    ∃ t ∈ allCases, ∃ W' a b, stochastic W' ∧ onSlots W' t ∧ Spike.grows m W' a b := by
  obtain ⟨s,hsub,he⟩ := Finset.exists_superset_card_eq hs (by decide +kernel)
  obtain ⟨t,ht,p,q,matchs⟩ := classify _ (witness_pos W hw s hsub) ((witness_card s).trans he)
  let W' := fun i j => W (perm p i) (perm q j)
  refine ⟨t,ht,W',fun i => u (perm q i),fun i => v (perm q i),?_,?_,?_⟩
  · intro i
    exact ⟨fun j => (hw _).1 _, (sum_perm q (W (perm p i))).trans (hw _).2⟩
  · intro i j h
    apply (matchs i j).mp
    apply decide_eq_true
    exact hsub (by simpa [active,W'] using h)
  · intro x y hn
    let z := fun i => x*u i+y*v i
    have e : mv W' (fun j => z (perm q j)) = fun i => mv W z (perm p i) := by
      funext i
      exact sum_perm q (fun j => W (perm p i) j*z j)
    change 4/(4-m)*F m (fun i => z (perm q i)) < F m (mv W' (fun i => z (perm q i)))
    rw [e,F_perm,F_perm]
    exact hg x y hn

#print axioms classify_growth
end Tetra.Spike.Cover
