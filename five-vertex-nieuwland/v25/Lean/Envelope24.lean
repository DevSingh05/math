import Seven24
/-! Use one extremal moving point for each row after projecting
out the individual pole weights. The subsequent three projections
are shared by all five points and retain scale and spread. -/
noncomputable section
namespace Five.Envelope24
open Tetra FourVertex Eliminate24 Seven24
open Hinge23 (peak atMost point)
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

abbrev Panel := Vertex → Plane
abbrev Line := ℝ × ℝ × ℝ
abbrev Term := ℝ × ℝ × ℝ × Line

def pay (Y : Panel) (r : Seven24.Row) (i : Vertex) := (Y i).1*r.1 + (Y i).2*r.2.1
def compress (Y : Panel) (r : Seven24.Row) : Term :=
  (r.1,r.2.1,r.2.2.1,peak (pay Y r),r.2.2.2)
def system (W D : Plane) (Y : Panel) : List Term :=
  [(0,0,-1,0,0,0),(0,0,1,0,1,-1)] ++ (rows W D).map (compress Y)
def lines (W D : Plane) (Y : Panel) : List Line :=
  Eliminate24.drop (Eliminate24.drop (Eliminate24.drop (system W D Y)))

def spread (W D : Plane) (Y : Panel) (s b : ℝ) :=
  ∃ a : ℝ, 0 ≤ a ∧ a+b ≤ 1 ∧ ∃ t : Plane, ∀ i, member W D (s • Y i+t) a b

variable {Y : Panel} {s b a x y : ℝ} {W D : Plane}

lemma support (p : 0≤s) (r : Seven24.Row) :
    push x (push y (eval3 a s b)) (compress Y r) ≤ 0 ↔
    ∀ i, eval4 (s • Y i+(x,y)).1 (s • Y i+(x,y)).2 a b r ≤ 0 := by
  simp only [compress,value,val3,val2,val4,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  constructor
  · intro g i
    have u := mul_le_mul_of_nonneg_left (atMost (pay Y r) i) p
    unfold pay at *
    linarith only [g,u]
  intro g
  obtain ⟨i,e⟩ := point (pay Y r)
  rw [e]
  unfold pay
  linarith only [g i]

lemma fixed (p : 0≤s) :
    check (push x (push y (eval3 a s b))) (system W D Y) ↔
    0≤a ∧ a+b≤1 ∧ ∀ i,member W D (s • Y i+(x,y)) a b := by
  simp only [←one,system,check,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map]
  simp only [support p]
  simp only [value,val3,val2,mul_zero,mul_one,mul_neg,zero_add,add_zero]
  constructor
  · rintro ⟨⟨g,h,_⟩,q⟩
    exact ⟨by linarith,by linarith,fun i r k => q r k i⟩
  rintro ⟨g,h,q⟩
  exact ⟨⟨by linarith,by linarith,by simp⟩,fun r k i => q i r k⟩

theorem exact (p : 0≤s) :
    check (eval2 s b) (lines W D Y) ↔ spread W D Y s b := by
  simp only [lines,project]
  change (∃ a y x, check (push x (push y (eval3 a s b))) (system W D Y)) ↔ _
  simp only [fixed p]
  constructor
  · rintro ⟨a,y,x,l,h,k⟩
    exact ⟨a,l,h,(x,y),k⟩
  rintro ⟨a,l,h,⟨x,y⟩,k⟩
  exact ⟨a,y,x,l,h,k⟩
#print axioms support
#print axioms exact
end Five.Envelope24
