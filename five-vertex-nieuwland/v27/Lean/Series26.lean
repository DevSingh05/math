import Passage25
/-! Homogeneous subdivision in one nonnegative parameter. Coefficients
are integers in ascending order. Integer convolutions are the only
nonlinear operation required in the verifier. -/
namespace Five.Path26
set_option maxRecDepth 31000
set_option maxHeartbeats 4300000

structure Z where
  terms : List ℤ

def add : List ℤ → List ℤ → List ℤ
  | [],b => b
  | a,[] => a
  | a::p,b::q => (a+b)::add p q
def times (a : ℤ) (q : List ℤ) := q.map (a*·)
def conv : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => add (times a q) (0::conv p q)
instance : Add Z := ⟨fun a b => ⟨add a.terms b.terms⟩⟩
instance : Sub Z := ⟨fun a b => ⟨add a.terms (times (-1) b.terms)⟩⟩
instance : Mul Z := ⟨fun a b => ⟨conv a.terms b.terms⟩⟩
def scalar (n : ℤ) : Z := ⟨[n]⟩
def line (a b : ℤ) : Z := ⟨[a,b]⟩
def pos (p : Z) : Prop :=
  0 < p.terms.headD 0 ∧ ∀ v ∈ p.terms, 0 ≤ v
instance (p : Z) : Decidable (pos p) := by unfold pos;infer_instance

noncomputable section
def sum (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::p => (a:ℝ)+x*sum x p
def ev (x : ℝ) (p : Z) := sum x p.terms
variable {x : ℝ} {p : Z}

lemma sum_add (x : ℝ) (a b : List ℤ) :
    sum x (add a b)=sum x a+sum x b := by
  induction a generalizing b with
  | nil => simp [sum,add]
  | cons i l ih =>
    cases b
    · simp [sum,add]
    simp only [sum,add,ih,Int.cast_add]
    ring
lemma sum_times (x : ℝ) (a : ℤ) (b : List ℤ) :
    sum x (times a b)=a*sum x b := by
  unfold times
  induction b with
  | nil => simp [sum]
  | cons i l ih =>
    simp only [List.map_cons,sum,ih,Int.cast_mul]
    ring
lemma sum_conv (x : ℝ) (a b : List ℤ) :
    sum x (conv a b)=sum x a*sum x b := by
  induction a with
  | nil => simp [sum,conv]
  | cons i l ih =>
    rw [conv,sum_add,sum_times,sum,sum,ih]
    push_cast;ring

@[simp] lemma ep (x : ℝ) (a b : Z) : ev x (a+b)=ev x a+ev x b :=
  sum_add x a.terms b.terms
@[simp] lemma es (x : ℝ) (a b : Z) : ev x (a-b)=ev x a-ev x b := by
  change sum x (add a.terms (times (-1) b.terms))=_
  rw [sum_add,sum_times];simp [ev,sub_eq_add_neg]
@[simp] lemma em (x : ℝ) (a b : Z) : ev x (a*b)=ev x a*ev x b :=
  sum_conv x a.terms b.terms
@[simp] lemma ec (x : ℝ) (n : ℤ) : ev x (scalar n)=(n:ℝ) := by simp [ev,scalar,sum]
@[simp] lemma el (x : ℝ) (a b : ℤ) : ev x (line a b)=a+x*b := by simp [ev,line,sum]

lemma nn (k : 0≤x) (a : List ℤ) (h : ∀ i ∈ a, 0 ≤ i) : 0≤sum x a := by
  induction a with
  | nil => exact le_rfl
  | cons i t ih =>
    exact add_nonneg (show (0:ℝ) ≤ i by exact_mod_cast h i (.head _))
      (mul_nonneg k (ih fun j m => h j (.tail _ m)))

theorem positive (k : 0≤x) (h : pos p) : 0<ev x p := by
  rcases p with ⟨_|⟨a,t⟩⟩
  · simp [pos] at h
  exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1)
    (mul_nonneg k (nn k t (fun j m => h.2 j (.tail _ m))))
#print axioms positive
end
end Five.Path26
