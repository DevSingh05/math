import RightInterval

/-! Exact expansions about the symmetric tetrahedron.
A term at the perturbed shape equals its central value plus the dot product
of the six nonnegative perturbations with a vector of secant slopes.
The slopes may depend on the perturbations. The interval bounds do not. -/
noncomputable section
namespace SharpRight.Secant
open Real
set_option maxHeartbeats 2500000

structure Vec (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  g : α
  deriving DecidableEq

namespace Vec

def dot (x y : Vec ℝ) : ℝ :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e + x.g*y.g

def bind (b : Vec I) (x : Vec ℝ) : Prop :=
  b.a.mem x.a ∧ b.b.mem x.b ∧ b.c.mem x.c ∧ b.d.mem x.d ∧ b.e.mem x.e ∧ b.g.mem x.g

def same {α : Type} (a : α) : Vec α := ⟨a,a,a,a,a,a⟩

def box : Vec I := same ⟨0,1000000⟩

def plus (x y : Vec I) : Vec I :=
  ⟨x.a.plus y.a,x.b.plus y.b,x.c.plus y.c,x.d.plus y.d,x.e.plus y.e,x.g.plus y.g⟩

def scale (x : Vec I) (y : I) : Vec I :=
  ⟨x.a.times y,x.b.times y,x.c.times y,x.d.times y,x.e.times y,x.g.times y⟩

def neg (x : Vec I) : Vec I := ⟨x.a.neg,x.b.neg,x.c.neg,x.d.neg,x.e.neg,x.g.neg⟩

def total (x : Vec I) : I :=
  let r := scale x ⟨0,1000000⟩
  ((((r.a.plus r.b).plus r.c).plus r.d).plus r.e).plus r.g

def add (x y : Vec ℝ) : Vec ℝ :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.g+y.g⟩

def mul (x : Vec ℝ) (y : ℝ) : Vec ℝ :=
  ⟨x.a*y,x.b*y,x.c*y,x.d*y,x.e*y,x.g*y⟩

def minus (x : Vec ℝ) : Vec ℝ := ⟨-x.a,-x.b,-x.c,-x.d,-x.e,-x.g⟩

theorem dot_add (x y z : Vec ℝ) : x.dot (y.add z) = x.dot y + x.dot z := by
  unfold dot add
  ring
theorem dot_mul (x y : Vec ℝ) (k : ℝ) : x.dot (y.mul k) = x.dot y * k := by
  unfold dot mul
  ring
theorem dot_minus (x y : Vec ℝ) : x.dot (y.minus) = -x.dot y := by
  unfold dot minus
  ring

variable {x y : Vec ℝ} {p q : Vec I}

theorem plus_ok (h : p.bind x) (k : q.bind y) : (p.plus q).bind (x.add y) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨l,m,n,o,r,s⟩ := k
  exact ⟨I.add a l,I.add b m,I.add c n,I.add d o,I.add e r,I.add f s⟩

theorem neg_ok (h : p.bind x) : p.neg.bind x.minus := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨I.minus a,I.minus b,I.minus c,I.minus d,I.minus e,I.minus f⟩

theorem scale_ok (h : p.bind x) {u : I} {z : ℝ} (k : u.mem z) : (p.scale u).bind (x.mul z) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨I.mul a k,I.mul b k,I.mul c k,I.mul d k,I.mul e k,I.mul f k⟩

theorem total_ok (h : p.bind x) (k : box.bind y) : p.total.mem (y.dot x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨l,m,n,o,r,s⟩ := k
  unfold dot
  rw [mul_comm y.a,mul_comm y.b,mul_comm y.c,mul_comm y.d,mul_comm y.e,mul_comm y.g]
  exact I.add (I.add (I.add (I.add (I.add (I.mul a l) (I.mul b m)) (I.mul c n))
    (I.mul d o)) (I.mul e r)) (I.mul f s)

end Vec

structure Form where
  base : I
  ds : Vec I
  deriving DecidableEq

namespace Form

def full (p : Form) : I := p.base.plus p.ds.total
def const (u : I) : Form := ⟨u,Vec.same (I.point 0)⟩
def plus (p q : Form) : Form := ⟨p.base.plus q.base,p.ds.plus q.ds⟩
def neg (p : Form) : Form := ⟨p.base.neg,p.ds.neg⟩
def sub (p q : Form) : Form := p.plus q.neg
def mul (p q : Form) : Form :=
  ⟨p.base.times q.base,(p.ds.scale q.full).plus (q.ds.scale p.base)⟩
def inv (p : Form) : Form :=
  ⟨p.base.inv,p.ds.neg.scale (p.full.inv.times p.base.inv)⟩
def div (p q : Form) : Form := p.mul q.inv
def root (p : Form) (u v : I) : Form :=
  ⟨u,p.ds.scale (v.plus u).inv⟩

end Form

structure Bound (w : Vec ℝ) (x₀ x : ℝ) (p : Form) : Prop where
  center : p.base.mem x₀
  slope : ∃ m : Vec ℝ, p.ds.bind m ∧ x = x₀ + w.dot m

namespace Bound
variable {w : Vec ℝ} {x₀ y₀ x y : ℝ} {p q : Form}

theorem full (h : Bound w x₀ x p) (hw : Vec.box.bind w) : p.full.mem x := by
  obtain ⟨m,hm,e⟩ := h.slope
  rw [e]
  exact I.add h.center (Vec.total_ok hm hw)

theorem const {u : I} (h : u.mem x) : Bound w x x (Form.const u) :=
  ⟨h,Vec.same 0,⟨I.zero,I.zero,I.zero,I.zero,I.zero,I.zero⟩,by simp [Vec.dot,Vec.same]⟩

theorem plus (h : Bound w x₀ x p) (k : Bound w y₀ y q) : Bound w (x₀+y₀) (x+y) (p.plus q) := by
  obtain ⟨m,hm,e⟩ := h.slope
  obtain ⟨n,hn,f⟩ := k.slope
  exact ⟨I.add h.center k.center,m.add n,Vec.plus_ok hm hn,by rw [e,f,Vec.dot_add]; ring⟩

theorem neg (h : Bound w x₀ x p) : Bound w (-x₀) (-x) p.neg := by
  obtain ⟨m,hm,e⟩ := h.slope
  exact ⟨I.minus h.center,m.minus,Vec.neg_ok hm,by rw [e,Vec.dot_minus]; ring⟩

theorem sub (h : Bound w x₀ x p) (k : Bound w y₀ y q) :
    Bound w (x₀-y₀) (x-y) (p.sub q) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.plus k.neg

theorem mul (h : Bound w x₀ x p) (k : Bound w y₀ y q) (hw : Vec.box.bind w) :
    Bound w (x₀*y₀) (x*y) (p.mul q) := by
  obtain ⟨m,hm,e⟩ := h.slope
  obtain ⟨n,hn,f⟩ := k.slope
  refine ⟨I.mul h.center k.center,(m.mul y).add (n.mul x₀),
    Vec.plus_ok (Vec.scale_ok hm (k.full hw)) (Vec.scale_ok hn h.center),?_⟩
  rw [Vec.dot_add,Vec.dot_mul,Vec.dot_mul,e,f]
  ring

theorem sq (h : Bound w x₀ x p) (hw : Vec.box.bind w) :
    Bound w (x₀^2) (x^2) (p.mul p) := by
  rw [pow_two,pow_two]
  exact h.mul h hw

theorem inv (h : Bound w x₀ x p) (hw : Vec.box.bind w)
    (hp : 0 < p.base.a ∧ 0 < p.full.a) : Bound w x₀⁻¹ x⁻¹ p.inv := by
  obtain ⟨m,hm,e⟩ := h.slope
  have t := I.recip h.center hp.1
  have u := I.recip (h.full hw) hp.2
  refine ⟨t,m.minus.mul (x⁻¹*x₀⁻¹),Vec.scale_ok (Vec.neg_ok hm) (I.mul u t),?_⟩
  rw [Vec.dot_mul,Vec.dot_minus,show w.dot m = x-x₀ by linarith only [e]]
  have hx := I.pos (h.full hw) hp.2
  have hx₀ := I.pos h.center hp.1
  field_simp
  ring

theorem div (h : Bound w x₀ x p) (k : Bound w y₀ y q) (hw : Vec.box.bind w)
    (hp : 0 < q.base.a ∧ 0 < q.full.a) :
    Bound w (x₀/y₀) (x/y) (p.div q) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hw hp) hw

theorem sqrt (h : Bound w x₀ x p) (hw : Vec.box.bind w) (u v : I)
    (hp : p.base.fitsRoot u ∧ p.full.fitsRoot v) :
    Bound w (√x₀) (√x) (p.root u v) := by
  obtain ⟨m,hm,e⟩ := h.slope
  have t := I.sqrt h.center hp.1
  have r := I.sqrt (h.full hw) hp.2
  have q := I.add r t
  have b : 0 < (v.plus u).a := add_pos hp.2.1 hp.1.1
  refine ⟨t,m.mul (√x+√x₀)⁻¹,Vec.scale_ok hm (I.recip q b),?_⟩
  rw [Vec.dot_mul,show w.dot m = x-x₀ by linarith only [e]]
  have h₀ := Real.sq_sqrt (Real.sqrt_pos.mp (I.pos t hp.1.1)).le
  have h₁ := Real.sq_sqrt (Real.sqrt_pos.mp (I.pos r hp.2.1)).le
  rw [← sub_eq_iff_eq_add',← div_eq_mul_inv]
  apply (eq_div_iff (I.pos q b).ne').mpr
  linarith only [h₀,h₁]

theorem cast (h : Bound w x₀ x p) (r : Form) (eq : p = r) : Bound w x₀ x r :=
  eq ▸ h

theorem within (h : Bound w x₀ x p) (hw : Vec.box.bind w) (i : I)
    (ok : i.a ≤ p.full.a ∧ p.full.b ≤ i.b) : i.mem x :=
  ⟨(mono ok.1).trans (h.full hw).1,(h.full hw).2.trans (mono ok.2)⟩
end Bound

end SharpRight.Secant
