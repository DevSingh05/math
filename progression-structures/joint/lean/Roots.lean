import Mathlib.Tactic

/-!
A walk takes values in relations, including multivalued correspondences.
Portions of two lifts need not agree. Only the existence of a lift of
the actual walk in question is used.
-/
namespace RootWalk

variable {V C X : Type*}
abbrev RelX (X : Type*) := X → X → Prop
abbrev Graph (V C X : Type*) := ℕ → V → V → RelX X → C → Prop

def opp (r : RelX X) : RelX X := fun x y => r y x
def join (r s : RelX X) : RelX X := fun x z => ∃ y, r x y ∧ s y z

inductive Path (G : Graph V C X) (h : ℕ) : V → V → RelX X → ℕ → Prop where
 | nil (u : V) : Path G h u u Eq 0
 | one {u v l A i} : G l u v A i → h ≤ l → Path G h u v A 1
 | cat {u v w P Q m n} : Path G h u v P m → Path G h v w Q n →
       Path G h u w (join P Q) (m+n)

def Sym (G : Graph V C X) : Prop := ∀ ⦃l u v A i⦄, G l u v A i → G l v u (opp A) i

variable {G : Graph V C X} {h t r m n : ℕ} {u v z : V} {P : RelX X}

theorem Path.rev (g : Sym G) (p : Path G h u v P m) : Path G h v u (opp P) m := by
  induction p with
  | nil u =>
    have he : opp (Eq : RelX X) = Eq := by
      funext a b; exact propext eq_comm
    rw [he]; exact .nil _
  | one e l => exact .one (g e) l
  | @cat u v w P Q a b _ _ ia ib =>
    have he : opp (join P Q) = join (opp Q) (opp P) := by
      funext x y
      simp only [join,opp,and_comm]
    rw [he, Nat.add_comm]
    exact .cat ib ia

theorem Path.lower (p : Path G (h+1) u v P m) : Path G h u v P m := by
  induction p with
  | nil => exact .nil _
  | one e l => exact .one e (by omega)
  | cat _ _ ia ib => exact .cat ia ib

def Near (G : Graph V C X) (h r : ℕ) (z u : V) :=
  ∃ m P, Path G h z u P m ∧ m ≤ r

def Mark (G : Graph V C X) (h : ℕ) (u : V) (i : C) :=
  ∃ v A, G h u v A i

def Old (G : Graph V C X) (h : ℕ) (u : V) (i : C) :=
  ∃ k < h, Mark G k u i

def Connect (S : C → X → Prop) (P : RelX X) (i j : C) :=
  ∃ x y, S i x ∧ P x y ∧ S j y

def Good (G : Graph V C X) (S : C → X → Prop) (h r : ℕ) (z : V) :=
  ∀ ⦃u v P m i j⦄, Near G h r z u → Near G h r z v →
    Path G h u v P m → m ≤ r → Old G h u i → Old G h v j → Connect S P i j

structure Test (G : Graph V C X) (S : C → X → Prop) (h r : ℕ) : Prop where
  aligned : ∀ ⦃u v P m i j⦄, Path G (h+1) u v P m → m ≤ r →
    Mark G h u i → Mark G h v j → Connect S P i j
  separated : ∀ ⦃u v a b A i P Q m n k l x y s t⦄,
    G h u v A i → Path G (h+1) a u P m → m ≤ r →
    Path G (h+1) v b Q n → n ≤ r → S k x → P x y → A y s → Q s t → S l t → S i y

theorem Near.lower {R : ℕ} (p : Near G (h+1) r z u) (hr : r ≤ R) :
    Near G h R z u := by
  obtain ⟨_,_,a,b⟩ := p
  exact ⟨_,_,a.lower,b.trans hr⟩

variable {S : C → X → Prop}

theorem escape {R : ℕ} {i j : C} (g : Sym G) (a : Test G S h r)
    (size : 2*r+1 ≤ R) (ok : Good G S h R z)
    (hu : Near G (h+1) r z u) (hv : Near G (h+1) r z v)
    (p : Path G (h+1) u v P m) (hm : m ≤ r)
    (newmark : Mark G h u i) (oldmark : Old G h v j)
    (fail : ¬Connect S P i j) : ∃ w, Good G S (h+1) r w := by
  obtain ⟨w,A,e⟩ := newmark
  have edge : Path G h u w A 1 := .one e le_rfl
  have only_new : ∀ ⦃b l⦄, Near G (h+1) r w b → Old G (h+1) b l → Mark G h b l := by
    rintro b l ⟨n,Q,q,hn⟩ ⟨t,ht,mk⟩
    by_cases hh : t = h
    · exact hh ▸ mk
    obtain ⟨d,W,sw,hd⟩ := hu
    have hb : Near G h R z b :=
      ⟨_,_,(sw.lower.cat edge).cat q.lower,by omega⟩
    have lift := ok (hv.lower (by omega)) hb
      (((p.rev g).lower.cat edge).cat q.lower) (by omega)
      oldmark (show Old G h b l from ⟨t,by omega,mk⟩)
    obtain ⟨x,y,sx,⟨s,⟨o,rp,ae⟩,qs⟩,sy⟩ := lift
    have so := a.separated e (p.rev g) hm q hn sx rp ae qs sy
    exact (fail ⟨o,x,so,rp,sx⟩).elim
  exact ⟨w, fun _ _ _ _ _ _ x y b n c d =>
    a.aligned b n (only_new x c) (only_new y d)⟩

theorem advance {R : ℕ} (g : Sym G) (a : Test G S h r)
    (size : 2*r+1 ≤ R) (ok : Good G S h R z) : ∃ w, Good G S (h+1) r w := by
  by_cases good : Good G S (h+1) r z
  · exact ⟨z,good⟩
  unfold Good at good
  push Not at good
  obtain ⟨u,v,P,m,i,j,hu,hv,p,hm,⟨l,hl,mi⟩,⟨t,ht,mj⟩,fail⟩ := good
  by_cases li : l = h
  · subst l
    by_cases tj : t = h
    · subst t; exact (fail (a.aligned p hm mi mj)).elim
    exact escape g a size ok hu hv p hm mi ⟨t,by omega,mj⟩ fail
  by_cases tj : t = h
  · subst t
    refine escape g a size ok hv hu (p.rev g) hm mj ⟨l,by omega,mi⟩ ?_
    rintro ⟨x,y,hx,hp,hy⟩
    exact fail ⟨y,x,hy,hp,hx⟩
  exact (fail (ok (hu.lower (by omega)) (hv.lower (by omega)) p.lower
      (by omega) ⟨l,by omega,mi⟩ ⟨t,by omega,mj⟩)).elim

theorem missing [Nonempty V] (G : Graph V C X) (S : C → X → Prop) (g : Sym G)
    (H : ℕ) (R : ℕ → ℕ) (size : ∀ i < H, 2*R (i+1)+1 ≤ R i)
    (test : ∀ i < H, Test G S i (R (i+1)))
    (bound : ∀ ⦃l u v A i⦄, G l u v A i → l < H)
    (c d : C) (disj : ∀ x, S c x → S d x → False) :
    ∃ z, ¬ ((∃ l, Mark G l z c) ∧ (∃ l, Mark G l z d)) := by
  have loop (k : ℕ) (hk : k ≤ H) : ∃ z, Good G S k (R k) z := by
    induction k with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨v,?_⟩
      rintro _ _ _ _ _ _ _ _ _ _ ⟨_,hl,_⟩
      omega
    | succ k ih =>
      obtain ⟨v,ok⟩ := ih (by omega)
      exact advance g (test k hk) (size k hk) ok
  obtain ⟨z,ok⟩ := loop H le_rfl
  refine ⟨z,?_⟩
  rintro ⟨⟨l,v,A,e⟩,⟨k,w,B,f⟩⟩
  have h0 : Near G H (R H) z z := ⟨0,_,.nil _,Nat.zero_le _⟩
  obtain ⟨x,y,hx,hxy,hy⟩ := ok h0 h0 (.nil _) (Nat.zero_le _)
    (show Old G H z c from ⟨l,bound e,v,A,e⟩)
    (show Old G H z d from ⟨k,bound f,w,B,f⟩)
  exact disj x hx (hxy.symm ▸ hy)

end RootWalk

#print axioms RootWalk.escape
#print axioms RootWalk.advance
#print axioms RootWalk.missing
