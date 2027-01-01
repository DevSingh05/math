import Passage25
/-! A rectangle of folded parameters. Each coordinate of the translation
has its own affine dependence. Every supporting inequality is affine
in either variable with the other one fixed. -/
noncomputable section
namespace Five.Dir26Grid
open Tetra Real
open Offset24 (Tile)
open Dir24Kite (placed sides)
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

def slab (m : Tile) (a b c d : ℝ) :=
  ∃ x y u v : ℝ, placed m a c x u ∧ placed m b c y u ∧
    placed m a d x v ∧ placed m b d y v

def mix (a b t : ℝ) := (1-t)*a+t*b
def ratio (a b x : ℝ) := (x-a)/(b-a)

lemma covers {a b x : ℝ} (l : a≤x) (h : x≤b) :
    0≤ratio a b x ∧ ratio a b x≤1 ∧ mix a b (ratio a b x)=x := by
  rcases l.eq_or_lt with k|k
  · subst x;simp [mix,ratio]
  have p : 0<b-a := sub_pos.mpr (k.trans_le h)
  unfold ratio mix
  refine ⟨div_nonneg (sub_nonneg.mpr l) p.le,
    (div_le_one p).mpr (by linarith only [h]),?_⟩
  field_simp
  ring

variable {m : Tile} {a b c d X r u v x y t : ℝ}

lemma across (p : placed m a r x u) (q : placed m b r y u)
    (l : 0≤t) (h : t≤1) : placed m (mix a b t) r (mix x y t) u := by
  intro i
  obtain ⟨p1,p2,p3,p4⟩ := p i
  obtain ⟨q1,q2,q3,q4⟩ := q i
  unfold sides mix
  have f := sub_nonneg.mpr h
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg f p1,mul_nonneg l q1]
  · linarith only [mul_nonneg f p2,mul_nonneg l q2]
  · linarith only [mul_nonneg f p3,mul_nonneg l q3]
  linarith only [mul_nonneg f p4,mul_nonneg l q4]

lemma along (p : placed m X c x u) (q : placed m X d x v)
    (l : 0≤t) (h : t≤1) : placed m X (mix c d t) x (mix u v t) := by
  intro i
  obtain ⟨p1,p2,p3,p4⟩ := p i
  obtain ⟨q1,q2,q3,q4⟩ := q i
  unfold sides mix
  have f := sub_nonneg.mpr h
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg f p1,mul_nonneg l q1]
  · linarith only [mul_nonneg f p2,mul_nonneg l q2]
  · linarith only [mul_nonneg f p3,mul_nonneg l q3]
  linarith only [mul_nonneg f p4,mul_nonneg l q4]

theorem shifts (cert : slab m a b c d) :
    ∃ f g : ℝ → ℝ, ∀ X r, a≤X → X≤b → c≤r → r≤d → placed m X r (f X) (g r) := by
  obtain ⟨x,y,u,v,p,q,s,z⟩ := cert
  refine ⟨fun X => mix x y (ratio a b X),fun r => mix u v (ratio c d r),?_⟩
  intro X r x1 x2 r1 r2
  obtain ⟨l,h,k⟩ := covers x1 x2
  obtain ⟨w,j,e⟩ := covers r1 r2
  have f := along (across p q l h) (across s z l h) w j
  rw [k,e] at f
  exact f

theorem holds (cert : slab m a b c d)
    (xl : a≤X) (xh : X≤b) (rl : c≤r) (rh : r≤d) :
    Dir24Kite.holds m X r := by
  obtain ⟨f,g,w⟩ := shifts cert
  exact ⟨_,_,w X r xl xh rl rh⟩

theorem restrict (cert : slab m a b c d)
    (xl : a≤x ∧ x≤b) (xh : a≤y ∧ y≤b)
    (rl : c≤u ∧ u≤d) (rh : c≤v ∧ v≤d) :
    slab m x y u v := by
  obtain ⟨f,g,w⟩ := shifts cert
  exact ⟨f x,f y,g u,g v,w x u xl.1 xl.2 rl.1 rl.2,w y u xh.1 xh.2 rl.1 rl.2,
    w x v xl.1 xl.2 rh.1 rh.2,w y v xh.1 xh.2 rh.1 rh.2⟩
#print axioms shifts
#print axioms holds
#print axioms restrict
end Five.Dir26Grid
