import Passage23

/-! Independent normalized triangle offsets on two closed triangular
regions of the folded square. Equal and opposite translation slopes
cancel the mixed term in each supporting inequality. -/
noncomputable section
namespace Five.Dir24Kite
open Tetra Real
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

def sides (X r x y : ℝ) :=
  0≤r*x+X*y ∧ 0≤r*(1-x)+(1-X)*y ∧
  0≤(1-r)*(1-x)-(1-X)*y ∧ 0≤(1-r)*x-X*y

def placed (m : Fin 3 → Plane) (X r x y : ℝ) :=
  ∀ i, sides X r (x+(m i).1) (y+(m i).2)

def holds (m : Fin 3 → Plane) (X r : ℝ) :=
  ∃ x y, placed m X r x y

def lower (m : Fin 3 → Plane) :=
  ∃ a b c d, b-a+d-c=0 ∧ placed m 0 0 a c ∧
    placed m 0 (1/2) a d ∧ placed m (1/2) (1/2) b d

def upper (m : Fin 3 → Plane) :=
  ∃ a b c d, b-a+d-c=0 ∧ placed m 0 0 a c ∧
    placed m (1/2) 0 b c ∧ placed m (1/2) (1/2) b d

variable {K : Set Plane} {m : Fin 3 → Plane} {X r a b c d : ℝ}

lemma inside (cv : Convex ℝ K) (quad : Diamond22.contains K X r)
    (rh : r≤1/2) (g : sides X r a b) : (a,b)∈K := by
  obtain ⟨l,k,h,v⟩ := g
  rcases le_or_gt 0 b with t|t
  · apply Five.triangle cv _ _ _ quad.1 quad.2.1 quad.2.2.2
    all_goals simp only [area];linarith only [rh,t,h,v]
  have pr : 0<r := by linarith only [l,k,t]
  apply Five.triangle cv _ _ _ quad.1 quad.2.2.1 quad.2.1
  all_goals simp only [area];linarith only [pr,t,l,k]

theorem fit (cv : Convex ℝ K) (quad : Diamond22.contains K X r)
    (_xl : 0≤X) (_xh : X≤1/2) (_rl : 0≤r) (rh : r≤1/2)
    (ok : holds m X r) : ∃ Z : Plane, ∀ k, Z+m k ∈ K := by
  obtain ⟨x,y,w⟩ := ok
  exact ⟨(x,y),fun k => inside cv quad rh (w k)⟩

lemma affine (X r x y k : ℝ) :
    sides X r (x+k*X) (y-k*r) ↔
      0≤y*X+x*r+0 ∧ 0≤(-y)*X+(1-x-k)*r+y ∧
      0≤(y-k)*X+(x-1+k)*r+(1-x-y) ∧
      0≤(k-y)*X+(-x)*r+x := by
  unfold sides
  constructor <;> rintro ⟨p,q,s,t⟩ <;> split_ands <;> linarith only [p,q,s,t]

lemma lo (xl : 0≤X) (xr : X≤r) (rh : r≤1/2)
    (p : 0≤a*0+b*0+c) (q : 0≤a*0+b*(1/2)+c) (s : 0≤a*(1/2)+b*(1/2)+c) :
    0≤a*X+b*r+c := by
  linarith only [mul_nonneg (show 0≤1-2*r by linarith) p,
    mul_nonneg (show 0≤2*(r-X) by linarith) q,
    mul_nonneg (show 0≤2*X by linarith) s]

lemma hi (rl : 0≤r) (rx : r≤X) (xh : X≤1/2)
    (p : 0≤a*0+b*0+c) (q : 0≤a*(1/2)+b*0+c) (s : 0≤a*(1/2)+b*(1/2)+c) :
    0≤a*X+b*r+c := by
  linarith only [mul_nonneg (show 0≤1-2*X by linarith) p,
    mul_nonneg (show 0≤2*(X-r) by linarith) q,
    mul_nonneg (show 0≤2*r by linarith) s]

lemma move (m : Fin 3 → Plane) (X r a c k : ℝ) :
    placed m X r (a+k*X) (c-k*r) ↔
      ∀ i, sides X r ((a+(m i).1)+k*X) ((c+(m i).2)-k*r) := by
  unfold placed
  apply forall_congr'
  intro i
  rw [add_right_comm a,sub_add_eq_add_sub]

theorem lower_hold (f : lower m) (xl : 0≤X) (xr : X≤r) (rh : r≤1/2) :
    holds m X r := by
  obtain ⟨a,b,c,d,h,p,q,s⟩ := f
  let k := 2*(b-a)
  have u : a+k*(1/2)=b := by unfold k;ring
  have v : c-k*(1/2)=d := by unfold k;linarith only [h]
  have p0 := (move m 0 0 a c k).mp (by simpa only [mul_zero,add_zero,sub_zero] using p)
  have q0 := (move m 0 (1/2) a c k).mp (by simpa only [v,mul_zero,add_zero] using q)
  have s0 := (move m (1/2) (1/2) a c k).mp (by simpa only [u,v] using s)
  refine ⟨_,_,(move m X r a c k).mpr ?_⟩
  intro i
  obtain ⟨p1,p2,p3,p4⟩ := (affine _ _ _ _ _).mp (p0 i)
  obtain ⟨q1,q2,q3,q4⟩ := (affine _ _ _ _ _).mp (q0 i)
  obtain ⟨s1,s2,s3,s4⟩ := (affine _ _ _ _ _).mp (s0 i)
  exact (affine _ _ _ _ _).mpr ⟨lo xl xr rh p1 q1 s1,lo xl xr rh p2 q2 s2,
    lo xl xr rh p3 q3 s3,lo xl xr rh p4 q4 s4⟩

theorem upper_hold (f : upper m) (rl : 0≤r) (rx : r≤X) (xh : X≤1/2) :
    holds m X r := by
  obtain ⟨a,b,c,d,h,p,q,s⟩ := f
  let k := 2*(b-a)
  have u : a+k*(1/2)=b := by unfold k;ring
  have v : c-k*(1/2)=d := by unfold k;linarith only [h]
  have p0 := (move m 0 0 a c k).mp (by simpa only [mul_zero,add_zero,sub_zero] using p)
  have q0 := (move m (1/2) 0 a c k).mp (by simpa only [u,mul_zero,sub_zero] using q)
  have s0 := (move m (1/2) (1/2) a c k).mp (by simpa only [u,v] using s)
  refine ⟨_,_,(move m X r a c k).mpr ?_⟩
  intro i
  obtain ⟨p1,p2,p3,p4⟩ := (affine _ _ _ _ _).mp (p0 i)
  obtain ⟨q1,q2,q3,q4⟩ := (affine _ _ _ _ _).mp (q0 i)
  obtain ⟨s1,s2,s3,s4⟩ := (affine _ _ _ _ _).mp (s0 i)
  exact (affine _ _ _ _ _).mpr ⟨hi rl rx xh p1 q1 s1,hi rl rx xh p2 q2 s2,
    hi rl rx xh p3 q3 s3,hi rl rx xh p4 q4 s4⟩
#print axioms fit
#print axioms lower_hold
#print axioms upper_hold
end Five.Dir24Kite
