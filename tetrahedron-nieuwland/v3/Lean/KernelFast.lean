import FarTest
namespace Tetra.Far
namespace Fast
set_option maxHeartbeats 4000000
structure Form where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def form (p q : W) : Form :=
  ⟨-p 0*q 1 - p 1*q 0, -p 0*q 2 - p 2*q 0, -p 0*q 3 - p 3*q 0,
   -p 1*q 2 - p 2*q 1, -p 1*q 3 - p 3*q 1, -p 2*q 3 - p 3*q 2⟩

def reduce (price : Int) (x y : Form) : Form :=
  ⟨x.a-100*price*y.a, x.b-100*price*y.b, x.c-100*price*y.c,
   x.d-100*price*y.d, x.e-100*price*y.e, x.f-100*price*y.f⟩

def eval (x : Form) (v : Vertex) : Int :=
  x.a*D+x.b*(D-v 0)+x.c*(D-v 1)+x.d*(D-v 2)+x.e*(D-v 3)+x.f*(D-v 4)

def dot (a b : W) : ℤ := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

def move (m : A) (a : W) : W := fun j => dot a (fun i => m i j)

def coeff (price : ℤ) (m : A) (a b : W) : Form := reduce price (form (move m a) (move m b)) (form a b)

def test (a b c : Form) (v : Vertex) : Bool :=
  let x := eval a v
  let y := eval b v
  let z := eval c v
  decide (0 < x ∧ y*y < x*z)

def all (s : Cell) (f : Vertex → Bool) :=
  f (s 0) && f (s 1) && f (s 2) && f (s 3) && f (s 4) && f (s 5)

def goodM (a : W) : Bool :=
  decide (0 ≤ a 0 ∧ 0 ≤ a 1 ∧ 0 ≤ a 2 ∧ 0 ≤ a 3 ∧ a 0+a 1+a 2+a 3 = 4000)

def zero (p : W) : Bool := decide (p 0+p 1+p 2+p 3=0)

def quick (s : Cell) : Witness → Bool
  | .gain base price m p q =>
    decide (priceOK base price) && all s (fun v => decide (floorOK base v)) &&
    goodM (m 0) && goodM (m 1) && goodM (m 2) && goodM (m 3) &&
    zero p && zero q && all s (test (coeff price m p p) (coeff price m p q) (coeff price m q q))
  | .localFit => all s (fun v => decide (patchAt 0 v)) ||
      all s (fun v => decide (patchAt 1 v)) || all s (fun v => decide (patchAt 4 v))
  | .thin u v => all s (fun t => decide (low (t 0) (t 2) u ∧ low (t 1) (t 3) v))
  | .exclude p => zero p && all s (fun t => decide (eval (form p p) t < 0))

theorem eval_eq (a b : W) (v : Vertex) : eval (form a b) v = inner (table v) a b := by
  simp [eval,form,inner,table,Fin.sum_univ_four]
  ring

theorem coeff_eq (price : ℤ) (m : A) (a b : W) (v : Vertex) : eval (coeff price m a b) v = score price m a b v := by
  have mv (p : W) : move m p = transport m p := by
    funext i; simp [move,transport,dot,Fin.sum_univ_four]
  rw [score,← eval_eq,← eval_eq,coeff,mv,mv]
  unfold eval reduce
  ring

theorem symm (a b : W) : form a b = form b a := by
  unfold form
  congr 1 <;> ring

theorem test_ok (price : ℤ) (m : A) (p q : W) (v : Vertex)
    (h : test (coeff price m p p) (coeff price m p q) (coeff price m q q) v = true) : rankCheck price m p q v := by
  have eq : coeff price m q p = coeff price m p q := by
    unfold coeff; rw [symm (move m q) (move m p),symm q p]
  simp only [test,decide_eq_true_eq] at h
  simp only [rankCheck,← coeff_eq,eq]
  exact ⟨h.1,by linarith only [h.2]⟩

theorem each {s : Cell} {f : Vertex → Bool} (h : all s f = true) : ∀ i, f (s i) = true := by
  simp only [all,Bool.and_eq_true] at h
  intro i
  fin_cases i <;> tauto

theorem ok (s : Cell) (w : Witness) (h : quick s w = true) : leaf s w := by
  cases w with
  | exclude p =>
    simp only [quick,zero,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨by simpa [Fin.sum_univ_four] using h.1,
      fun j => by simpa [eval_eq] using each h.2 j⟩
  | localFit =>
    simp only [quick,Bool.or_eq_true] at h
    rcases h with (a|a)|a
    · exact Or.inl (fun j => of_decide_eq_true (each a j))
    · exact Or.inr (Or.inl (fun j => of_decide_eq_true (each a j)))
    · exact Or.inr (Or.inr (fun j => of_decide_eq_true (each a j)))
  | thin u v =>
    simp only [quick] at h
    exact fun j => of_decide_eq_true <| each h j
  | gain base price m p q =>
    simp only [quick,zero,goodM,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨okP,okB⟩,u⟩,v⟩,w⟩,x⟩,y⟩,z⟩,t⟩ := h
    refine ⟨okP,fun j => of_decide_eq_true (each okB j),?_,by simpa [Fin.sum_univ_four] using y,by simpa [Fin.sum_univ_four] using z,
      fun j => test_ok price m p q (s j) (each t j)⟩
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four,Fin.forall_fin_succ] <;> tauto
end Fast
end Tetra.Far
