import Panel21
/-! Heights choose the vertical sign. The remaining choice between
two horizontal signs is made after seeing the crossing position.
The inequalities below cover the complete interval of crossings. -/
noncomputable section
namespace Five.Fee21
open Real
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {B A J T G g r Z C X Y : ℝ}

def side (r x : ℝ) := max (-r*x) ((1-r)*x)

def fits (B A J T g r Z C : ℝ) :=
  r*T+max 0 (side r (A-g)-Z)+max B (side r (J+g)+Z)≤C

structure Plan (B A J T G C : ℝ) : Prop where
  nonneg : 0≤B
  a : 0≤A
  j : 0≤J
  total : A+J=T
  low : T≤C
  left : B+A+G≤C
  right : J+G≤C
  room : B+T≤C ∨ (2*B+T+A+G≤2*C ∧ B+T+J≤2*C)

lemma side_le (h : 0≤r) (k : r≤1) (e : X+Y=T)
    (p : 0≤C) (t : T≤C) (u : X≤C) (v : Y≤C) :
    r*T+side r X≤C := by
  rw [side,add_max,max_le_iff]
  constructor
  · linarith only [congrArg (fun x => r*x) e,mul_le_mul_of_nonneg_left v h,
      mul_le_mul_of_nonneg_right k p]
  linarith only [mul_le_mul_of_nonneg_left t h,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr k)]

lemma both (e : X+Y=T) (p : 0≤C) (t : T≤C) (u : X≤C) (v : Y≤C) :
    r*T+side r X+side r Y≤C := by
  unfold side
  simp only [add_max,max_add,max_le_iff]
  have k := congrArg (fun x => r*x) e
  split_ands <;> linarith only [e,k,p,t,u,v]

lemma sufficient (p : 0≤C) (t : T≤C) (l : A-g≤C) (u : J+g≤C)
    (e : A+J=T) (base : r*T+B≤C) (lt : r*T+side r (A-g)+B-Z≤C)
    (rt : r*T+side r (J+g)+Z≤C) : fits B A J T g r Z C := by
  have b := both (r:=r) (X:=A-g) (Y:=J+g) (by linarith only [e]) p t l u
  unfold fits
  simp only [add_max,max_add,max_le_iff]
  split_ands <;> linarith only [base,lt,rt,b]

lemma low_left (m : Plan B A J T G C) (n : |g|≤G)
    (h : 0≤r) (k : r≤1/2) (w : 2*B+T+A+G≤2*C) :
    r*T+side r (A-g)+B≤C := by
  have b : 0≤C-B := by linarith only [m.a,m.left,(abs_nonneg g).trans n]
  have q : J+g≤2*(C-B) := by linarith only [m.a,m.total,w,(abs_le.mp n).2]
  have t := mul_le_mul_of_nonneg_left q h
  have l := mul_le_mul_of_nonneg_left (show A-g≤C-B by linarith only [m.left,(abs_le.mp n).1])
    (show 0≤1-2*r by linarith only [k])
  have d := mul_le_mul_of_nonneg_left
    (show T+A-g≤2*(C-B) by linarith only [w,(abs_le.mp n).1]) h
  simp only [side,add_max,max_add,max_le_iff]
  constructor
  · linarith only [t,congrArg (fun x => r*x) m.total,mul_le_mul_of_nonneg_right k b]
  linarith only [l,d]

lemma join (m : Plan B A J T G C) (n : |g|≤G)
    (k : r≤1/2) (w : B+T+J≤2*C) :
    r*T+side r (J+g)+(r*T+side r (J+ -g))+B≤2*C := by
  have q := congrArg (fun x => r*x) m.total
  have y := mul_le_mul_of_nonneg_right k m.a
  have j := m.j
  obtain ⟨l,u⟩ := abs_le.mp n
  simp only [side,add_max,max_add,max_le_iff]
  split_ands <;> linarith only [m.total,m.left,m.low,m.a,w,q,y,j,l,u]

theorem choose (m : Plan B A J T G C) (n : |g|≤G)
    (h : 0≤r) (k : r≤1/2) (low : 0≤Z) (hi : Z≤B) :
    fits B A J T g r Z C ∨ fits B A J T (-g) r (B-Z) C := by
  obtain ⟨l,u⟩ := abs_le.mp n
  have p : 0≤C := by linarith only [m.a,m.j,m.total,m.low]
  have base : r*T+B≤C := by
    have t := mul_le_mul_of_nonneg_right k (show 0≤T by linarith only [m.a,m.j,m.total])
    rcases m.room with e|e
    · linarith only [e,t,m.a,m.j,m.total]
    linarith only [t,m.a,e.1,l,u]
  have plus := sufficient (r:=r) (Z:=Z) p m.low
    (show A-g≤C by linarith only [m.nonneg,m.left,l])
    (show J+g≤C by linarith only [m.right,u]) m.total base
  have minus := sufficient (r:=r) (Z:=B-Z) p m.low
    (show A- -g≤C by linarith only [m.nonneg,m.left,u])
    (show J+ -g≤C by linarith only [m.right,l]) m.total base
  rcases m.room with e|⟨e,d⟩
  · have full (j : ℝ) (hj : -G≤j) (hj0 : j≤0) :
        r*T+side r (A-j)≤C-B ∧ r*T+side r (J+j)≤C-B := by
      have w : J+j≤C-B := by linarith only [m.total,m.a,hj0,e]
      have t : A-j≤C-B := by linarith only [m.left,hj]
      have b : 0≤C-B := by linarith only [m.a,t,hj0]
      exact ⟨side_le h (by linarith) (by linarith only [m.total]) b (by linarith only [e]) t w,
        side_le h (by linarith) (by linarith only [m.total]) b (by linarith only [e]) w t⟩
    rcases le_total g 0 with a|a
    · obtain ⟨w,z⟩ := full g l a
      exact Or.inl (plus (by linarith only [w,low]) (by linarith only [z,hi]))
    obtain ⟨w,z⟩ := full (-g) (by linarith only [u]) (by linarith only [a])
    exact Or.inr (minus (by linarith only [w,hi]) (by linarith only [z,low]))
  have q := join m n k d
  rcases le_or_gt (r*T+side r (J+g)+Z) C with l|l
  · exact Or.inl (plus (by linarith only [low_left m n h k e,low]) l)
  have t : |-g|≤G := by rwa [abs_neg]
  exact Or.inr (minus (by linarith only [low_left m t h k e,hi]) (by linarith only [l,q]))
#print axioms choose
end Five.Fee21
