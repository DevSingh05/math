import Passage19
/-! Affine target maps allow a uniform interpolation loss. Along any
one coordinate a single output component varies in each squared norm. -/
noncomputable section
namespace Five.Bulk20
set_option maxHeartbeats 6500000
set_option maxRecDepth 32000

structure Box where
  a : ℝ
  h : ℝ
  d : ℝ
  e : ℝ
  t : ℝ
  r : ℝ
  s : ℝ
  w : ℝ

def atEnd (c r z : ℝ) := z=c-r ∨ z=c+r
def corners (b : Box) (P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∀ a h d e t, atEnd b.a b.r a → atEnd b.h b.r h →
    atEnd b.d b.s d → atEnd b.e b.s e → atEnd b.t b.w t → P a h d e t

def contains (b : Box) (a h d e t : ℝ) :=
  |a-b.a|≤b.r ∧ |h-b.h|≤b.r ∧ |d-b.d|≤b.s ∧ |e-b.e|≤b.s ∧ |t-b.t|≤b.w

lemma swing {z c r f k A B X Y : ℝ} {g : ℝ → ℝ} (hk : 0≤k)
    (eq : ∀ t, g t = (A*t+B)^2 + f-k*(X*t+Y)^2)
    (pt : |z-c|≤r) {u : ℝ}
    (test : ∀ y, atEnd c r y → u+A^2*r^2 < g y) : u < g z := by
  have l := test _ (Or.inl rfl)
  have h := test _ (Or.inr rfl)
  rw [eq] at l h ⊢
  have low := abs_le.mp pt
  have pr := (abs_nonneg _).trans pt
  rcases eq_or_lt_of_le pr with g|g
  · have w : z=c := by linarith
    rw [w];subst r;linarith only [l]
  have a : 0 ≤ z-(c-r) := by linarith
  have b : 0 ≤ c+r-z := by linarith
  have v : (c+r-z)*(u+A^2*r^2)+(z-(c-r))*(u+A^2*r^2) <
      (c+r-z)*((A*(c-r)+B)^2+f-k*(X*(c-r)+Y)^2)+
       (z-(c-r))*((A*(c+r)+B)^2+f-k*(X*(c+r)+Y)^2) := by
    rcases eq_or_lt_of_le a with m|m
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l (by linarith))
        (mul_le_mul_of_nonneg_left h.le a)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le b) (mul_lt_mul_of_pos_left h m)
  apply lt_of_mul_lt_mul_left _ g.le
  linarith only [v,mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg X)) a) b) g.le,
    mul_nonneg (sq_nonneg (A*(z-c))) g.le]

def cost (A B F X Y M k a h d e t : ℝ) :=
  (A+a*B+F*d)^2+(h*B+F*e)^2+(F*t)^2-k*((X+a*Y-M*d)^2+(h*Y-M*e)^2+(M*t)^2)

def loss (b : Box) (B F : ℝ) := 2*b.r^2*B^2+(2*b.s^2+b.w^2)*F^2

theorem interpolate {b : Box} {A B F X Y M k a h d e t : ℝ}
    (hk : 0≤k) (inbox : contains b a h d e t)
    (test : corners b (fun a h d e t => loss b B F < cost A B F X Y M k a h d e t)) :
    0 < cost A B F X Y M k a h d e t := by
  obtain ⟨pa,ph,pd,pe,pt⟩ := inbox
  refine swing (A:=B) (B:=A+F*d) (X:=Y) (Y:=X-M*d)
    (f:=(h*B+F*e)^2+(F*t)^2-k*((h*Y-M*e)^2+(M*t)^2))
    (g:=fun z => cost A B F X Y M k z h d e t) hk (by intro;unfold cost;ring) pa ?_
  intro a1 ha
  refine swing (A:=B) (B:=F*e) (X:=Y) (Y:=-M*e)
    (f:=(A+a1*B+F*d)^2+(F*t)^2-k*((X+a1*Y-M*d)^2+(M*t)^2))
    (g:=fun z => cost A B F X Y M k a1 z d e t) hk (by intro;unfold cost;ring) ph ?_
  intro h1 hh
  refine swing (A:=F) (B:=A+a1*B) (X:=-M) (Y:=X+a1*Y)
    (f:=(h1*B+F*e)^2+(F*t)^2-k*((h1*Y-M*e)^2+(M*t)^2))
    (g:=fun z => cost A B F X Y M k a1 h1 z e t) hk (by intro;unfold cost;ring) pd ?_
  intro d1 hd
  refine swing (A:=F) (B:=h1*B) (X:=-M) (Y:=h1*Y)
    (f:=(A+a1*B+F*d1)^2+(F*t)^2-k*((X+a1*Y-M*d1)^2+(M*t)^2))
    (g:=fun z => cost A B F X Y M k a1 h1 d1 z t) hk (by intro;unfold cost;ring) pe ?_
  intro e1 he
  refine swing (A:=F) (B:=0) (X:=M) (Y:=0)
    (f:=(A+a1*B+F*d1)^2+(h1*B+F*e1)^2-k*((X+a1*Y-M*d1)^2+(h1*Y-M*e1)^2))
    (g:=fun z => cost A B F X Y M k a1 h1 d1 e1 z) hk (by intro;unfold cost;ring) pt ?_
  intro t1 ht
  have g := test a1 h1 d1 e1 t1 ha hh hd he ht
  unfold loss at g
  linarith only [g]

#print axioms interpolate
end Five.Bulk20
