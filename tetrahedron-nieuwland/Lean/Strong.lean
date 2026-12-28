import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine witness test in squared-length coordinates.
We measure squared gaps in units of 1/200, so that the longest squared edge is 200.
Each witness has two switches. The first chooses C rather than D as common
image of k and l. The second chooses whether i maps to A or to B.
-/
namespace Strong
structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Choice := Bool × Bool
structure Form (α : Type) where
  a : α
  b : α
  c : α

/-- Four times 100000 times the difference of the two Gram forms,
with squared lengths in units of 1/200. The entries are K11, K12, K22.
If adj, shortest pair AC and other gaps AD,BC,BD,CD.
Otherwise shortest pair CD and other gaps AC,AD,BC,BD. -/
def gram {α : Type} [CommRing α] (adj : Bool) (o : Choice) (r : α) (p : Four α) :
    Form α :=
  let i := 200-r
  let a := 200-p.a
  let b := 200-p.b
  let c := 200-p.c
  let d := 200-p.d
  let x := if adj then (if o.1 then i else a) else (if o.1 then a else b)
  let y := if adj then (if o.1 then b else c) else (if o.1 then c else d)
  let u := if adj then 200+a else a+c
  let v := b+d
  let w := if adj then c else 200
  let e := if o.2 then x-y else y-x
  ⟨4*(100000*200-103000*i),
   2*100000*e - 103000*(u-v),
   100000*(2*(x+y)-200)-103000*(u+v-i-w)⟩

def quad (m : Form ℝ) (X Y : ℝ) := m.a*X^2+2*m.b*X*Y+m.c*Y^2
def Pos (adj : Bool) (o : Choice) (r : ℝ) (p : Four ℝ) : Prop :=
  ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → 0 < quad (gram adj o r p) X Y

def scale {α : Type} [Mul α] (s : α) (p : Four α) : Four α :=
  ⟨s*p.a,s*p.b,s*p.c,s*p.d⟩
def cast (p : Four ℤ) : Four ℝ := ⟨p.a,p.b,p.c,p.d⟩

def good (m : Form ℤ) : Bool := decide (0 < m.a ∧ m.b*m.b < m.a*m.c)
def check (adj : Bool) (o : Choice) (p : Four ℤ) : Bool :=
  good (gram adj o 7 (scale 7 p)) && good (gram adj o 36 (scale 36 p))

theorem pd {m : Form ℝ} (ha : 0 < m.a) (hd : m.b*m.b < m.a*m.c)
    {X Y : ℝ} (h : X ≠ 0 ∨ Y ≠ 0) : 0 < quad m X Y := by
  by_cases hy : Y = 0
  · have hx : X ≠ 0 := h.resolve_right (not_not.mpr hy)
    simp only [quad, hy, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    positivity
  have hpos : 0 < m.a * quad m X Y := by
    calc
      0 < (m.a*X+m.b*Y)^2+(m.a*m.c-m.b*m.b)*Y^2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hy))
      _ = _ := by unfold quad; ring
  exact pos_of_mul_pos_right hpos ha.le

theorem pass {s : Bool} {o : Choice} {r : ℤ} {p : Four ℤ}
    (hg : good (gram s o r (scale r p))) :
    Pos s o r (scale r (cast p)) := by
  have h : 0 < (gram s o r (scale r p)).a ∧
      (gram s o r (scale r p)).b * (gram s o r (scale r p)).b <
      (gram s o r (scale r p)).a * (gram s o r (scale r p)).c :=
    of_decide_eq_true hg
  let g := gram s o r (scale r p)
  have he : gram s o (r : ℝ) (scale r (cast p)) =
      (⟨(g.a:ℝ),(g.b:ℝ),(g.c:ℝ)⟩ : Form ℝ) := by
    rcases o with ⟨x,y⟩
    cases s <;> cases x <;> cases y <;> norm_num [g,gram,cast,scale]
  intro X Y hxy
  rw [he]
  apply pd _ _ hxy
  · change 0 < (g.a : ℝ)
    exact_mod_cast h.1
  · change (g.b : ℝ) * (g.b : ℝ) < (g.a : ℝ) * (g.c : ℝ)
    exact_mod_cast h.2

set_option maxHeartbeats 6000000

/-- For fixed test vector the quadratic value is affine in the five gaps. -/
theorem affine (s : Bool) (o : Choice) (X Y : ℝ) :
    ∃ k l a b c d : ℝ, ∀ r : ℝ, ∀ p : Four ℝ,
     quad (gram s o r p) X Y = k + l*r + a*p.a + b*p.b + c*p.c + d*p.d := by
  let f := fun (r a b c d : ℝ) => quad (gram s o r ⟨a,b,c,d⟩) X Y
  let k := f 0 0 0 0 0
  refine ⟨k, f 1 0 0 0 0-k, f 0 1 0 0 0-k, f 0 0 1 0 0-k, f 0 0 0 1 0-k, f 0 0 0 0 1-k, ?_⟩
  intro r p
  rcases o with ⟨x,y⟩
  cases s <;> cases x <;> cases y <;> simp only [k,f,quad,gram,Bool.false_eq_true,
    ite_true, ite_false] <;> ring

theorem strictWeighted {a b c d e p q r s t : ℝ}
    (h : 0 < a+b+c+d+e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    0 < a*p + b*q + c*r + d*s + e*t := by
  have h1 := mul_nonneg ha hp.le
  have h2 := mul_nonneg hb hq.le
  have h3 := mul_nonneg hc hr.le
  have h4 := mul_nonneg hd hs.le
  have h5 := mul_nonneg he ht.le
  by_cases hpa : 0 < a
  · linarith [mul_pos hpa hp]
  by_cases hpb : 0 < b
  · linarith [mul_pos hpb hq]
  by_cases hpc : 0 < c
  · linarith [mul_pos hpc hr]
  by_cases hpd : 0 < d
  · linarith [mul_pos hpd hs]
  have hpe : 0 < e := by linarith
  linarith [mul_pos hpe ht]

theorem radial {s : Bool} {o : Choice} {p : Four ℤ}
    (h : check s o p) (r : ℝ) (lo : 7 ≤ r) (hi : r ≤ 36) :
    Pos s o r (scale r (cast p)) := by
  intro X Y hxy
  obtain ⟨l,u⟩ := Bool.and_eq_true _ _ |>.mp h
  have left := pass l X Y hxy
  have right := pass u X Y hxy
  norm_num at left right
  obtain ⟨k,a,b,c,d,e,hf⟩ := affine s o X Y
  rw [hf] at left right ⊢
  simp only [scale] at left right ⊢
  have := strictWeighted (a:=36-r) (b:=r-7) (c:=0) (d:=0) (e:=0)
    (by linarith) (by linarith) (by linarith) le_rfl le_rfl le_rfl
    left right left left left
  linarith only [this]

def zero : Four ℤ := ⟨0,0,0,0⟩
def one : Four ℤ := ⟨1,1,1,1⟩
def mix (a b c d : ℝ) (u v w : Four ℤ) : Four ℝ :=
   ⟨(a-b)*u.a + ((b-c)*v.a + ((c-d)*w.a + d)),
    (a-b)*u.b + ((b-c)*v.b + ((c-d)*w.b + d)),
    (a-b)*u.c + ((b-c)*v.c + ((c-d)*w.c + d)),
    (a-b)*u.d + ((b-c)*v.d + ((c-d)*w.d + d))⟩

def certified (s : Bool) (o : Choice) (u v w : Four ℤ) : Bool :=
  check s o zero && check s o u && check s o v && check s o w && check s o one

theorem cell (s : Bool) (o : Choice) (u v w : Four ℤ) (r a b c d : ℝ)
    (lo : 7 ≤ r) (hi : r ≤ 36)
    (ha : a ≤ r) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c) (he : 0 ≤ d)
    (h : certified s o u v w) :
    Pos s o r (mix a b c d u v w) := by
  intro X Y hxy
  simp only [certified,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hpos := strictWeighted (a:=r-a) (b:=a-b) (c:=b-c) (d:=c-d) (e:=d)
    (by linarith) (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    (sub_nonneg.mpr hc) (sub_nonneg.mpr hd) he
    (radial h₁ r lo hi X Y hxy) (radial h₂ r lo hi X Y hxy)
    (radial h₃ r lo hi X Y hxy) (radial h₄ r lo hi X Y hxy) (radial h₅ r lo hi X Y hxy)
  obtain ⟨k,a',b',c',d',e',hf⟩ := affine s o X Y
  apply pos_of_mul_pos_right (a:=r) _ (by linarith)
  simp only [hf,mix,zero,one,cast,scale,Int.cast_one,Int.cast_zero] at hpos ⊢
  linarith only [hpos]
end Strong
namespace Strong
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem order_abcd (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : b ≤ a) (h2 : c ≤ b) (h3 : d ≤ c) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,1,0⟩
        r a b c d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,1,0⟩
        r a b c d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_abdc (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : b ≤ a) (h2 : d ≤ b) (h3 : c ≤ d) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,0,1⟩
        r a b d c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,0,1⟩
        r a b d c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_acbd (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : c ≤ a) (h2 : b ≤ c) (h3 : d ≤ b) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,0,1,0⟩ ⟨1,1,1,0⟩
        r a c b d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,0,1,0⟩ ⟨1,1,1,0⟩
        r a c b d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_acdb (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : c ≤ a) (h2 : d ≤ c) (h3 : b ≤ d) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,1,1⟩
        r a c d b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,1,1⟩
        r a c d b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_adbc (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : d ≤ a) (h2 : b ≤ d) (h3 : c ≤ b) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,0,0,1⟩ ⟨1,1,0,1⟩
        r a d b c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,0,0,1⟩ ⟨1,1,0,1⟩
        r a d b c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_adcb (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : a ≤ r) (h1 : d ≤ a) (h2 : c ≤ d) (h3 : b ≤ c) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨1,0,0,0⟩ ⟨1,0,0,1⟩ ⟨1,0,1,1⟩
        r a d c b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨1,0,0,0⟩ ⟨1,0,0,1⟩ ⟨1,0,1,1⟩
        r a d c b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_bacd (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : a ≤ b) (h2 : c ≤ a) (h3 : d ≤ c) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,1,0⟩
        r b a c d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,1,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,1,0⟩
        r b a c d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_badc (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : a ≤ b) (h2 : d ≤ a) (h3 : c ≤ d) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,0,1⟩
        r b a d c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,1,0,0⟩ ⟨1,1,0,0⟩ ⟨1,1,0,1⟩
        r b a d c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_bcad (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : c ≤ b) (h2 : a ≤ c) (h3 : d ≤ a) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨0,1,1,0⟩ ⟨1,1,1,0⟩
        r b c a d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,1,0,0⟩ ⟨0,1,1,0⟩ ⟨1,1,1,0⟩
        r b c a d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_bcda (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : c ≤ b) (h2 : d ≤ c) (h3 : a ≤ d) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,1⟩
        r b c d a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,1,0,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,1⟩
        r b c d a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_bdac (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : d ≤ b) (h2 : a ≤ d) (h3 : c ≤ a) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨0,1,0,1⟩ ⟨1,1,0,1⟩
        r b d a c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,1,0,0⟩ ⟨0,1,0,1⟩ ⟨1,1,0,1⟩
        r b d a c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_bdca (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : b ≤ r) (h1 : d ≤ b) (h2 : c ≤ d) (h3 : a ≤ c) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,1,0,0⟩ ⟨0,1,0,1⟩ ⟨0,1,1,1⟩
        r b d c a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,1,0,0⟩ ⟨0,1,0,1⟩ ⟨0,1,1,1⟩
        r b d c a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cabd (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : a ≤ c) (h2 : b ≤ a) (h3 : d ≤ b) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨1,0,1,0⟩ ⟨1,1,1,0⟩
        r c a b d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,0,1,0⟩ ⟨1,0,1,0⟩ ⟨1,1,1,0⟩
        r c a b d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cadb (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : a ≤ c) (h2 : d ≤ a) (h3 : b ≤ d) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨1,0,1,0⟩ ⟨1,0,1,1⟩
        r c a d b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,0,1,0⟩ ⟨1,0,1,0⟩ ⟨1,0,1,1⟩
        r c a d b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cbad (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : b ≤ c) (h2 : a ≤ b) (h3 : d ≤ a) (h4 : 0 ≤ d) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨0,1,1,0⟩ ⟨1,1,1,0⟩
        r c b a d lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,1,0⟩ ⟨0,1,1,0⟩ ⟨1,1,1,0⟩
        r c b a d lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cbda (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : b ≤ c) (h2 : d ≤ b) (h3 : a ≤ d) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,1⟩
        r c b d a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,1,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,1⟩
        r c b d a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cdab (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : d ≤ c) (h2 : a ≤ d) (h3 : b ≤ a) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨0,0,1,1⟩ ⟨1,0,1,1⟩
        r c d a b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,1,0⟩ ⟨0,0,1,1⟩ ⟨1,0,1,1⟩
        r c d a b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_cdba (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : c ≤ r) (h1 : d ≤ c) (h2 : b ≤ d) (h3 : a ≤ b) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,1,0⟩ ⟨0,0,1,1⟩ ⟨0,1,1,1⟩
        r c d b a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,1,0⟩ ⟨0,0,1,1⟩ ⟨0,1,1,1⟩
        r c d b a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dabc (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : a ≤ d) (h2 : b ≤ a) (h3 : c ≤ b) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨1,0,0,1⟩ ⟨1,1,0,1⟩
        r d a b c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,0,0,1⟩ ⟨1,0,0,1⟩ ⟨1,1,0,1⟩
        r d a b c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dacb (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : a ≤ d) (h2 : c ≤ a) (h3 : b ≤ c) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨1,0,0,1⟩ ⟨1,0,1,1⟩
        r d a c b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,0,0,1⟩ ⟨1,0,0,1⟩ ⟨1,0,1,1⟩
        r d a c b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dbac (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : b ≤ d) (h2 : a ≤ b) (h3 : c ≤ a) (h4 : 0 ≤ c) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ ⟨1,1,0,1⟩
        r d b a c lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (true,true) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ ⟨1,1,0,1⟩
        r d b a c lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dbca (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : b ≤ d) (h2 : c ≤ b) (h3 : a ≤ c) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ ⟨0,1,1,1⟩
        r d b c a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ ⟨0,1,1,1⟩
        r d b c a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dcab (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : c ≤ d) (h2 : a ≤ c) (h3 : b ≤ a) (h4 : 0 ≤ b) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ ⟨1,0,1,1⟩
        r d c a b lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ ⟨1,0,1,1⟩
        r d c a b lo hi h0 h1 h2 h3 h4 (by decide +kernel)

private theorem order_dcba (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0 : d ≤ r) (h1 : c ≤ d) (h2 : b ≤ c) (h3 : a ≤ b) (h4 : 0 ≤ a) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  cases s
  · refine ⟨(true,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell false (true,true) ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ ⟨0,1,1,1⟩
        r d c b a lo hi h0 h1 h2 h3 h4 (by decide +kernel)
  · refine ⟨(false,true), ?_⟩
    simpa only [mix,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,sub_add_cancel] using
      cell true (false,true) ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ ⟨0,1,1,1⟩
        r d c b a lo hi h0 h1 h2 h3 h4 (by decide +kernel)

/-- Every possible ordering of the other four deficits is covered.
The two choices of s account for shortest edges AC and CD. -/
theorem annulus (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0a : 0 ≤ a) (har : a ≤ r)
    (h0b : 0 ≤ b) (hbr : b ≤ r)
    (h0c : 0 ≤ c) (hcr : c ≤ r)
    (h0d : 0 ≤ d) (hdr : d ≤ r) :
    ∃ o, Pos s o r ⟨a,b,c,d⟩ := by
  rcases le_total b a with hba | hab
  · rcases le_total c a with hca | hac
    · rcases le_total c b with hcb | hbc
      · rcases le_total d a with hda | had
        · rcases le_total d b with hdb | hbd
          · rcases le_total d c with hdc | hcd
            · exact order_abcd r a b c d s lo hi har hba hcb hdc h0d
            · exact order_abdc r a b c d s lo hi har hba hdb hcd h0c
          · exact order_adbc r a b c d s lo hi har hda hbd hcb h0c
        · exact order_dabc r a b c d s lo hi hdr had hba hcb h0c
      · rcases le_total d a with hda | had
        · rcases le_total d c with hdc | hcd
          · rcases le_total d b with hdb | hbd
            · exact order_acbd r a b c d s lo hi har hca hbc hdb h0d
            · exact order_acdb r a b c d s lo hi har hca hdc hbd h0b
          · exact order_adcb r a b c d s lo hi har hda hcd hbc h0b
        · exact order_dacb r a b c d s lo hi hdr had hca hbc h0b
    · rcases le_total d c with hdc | hcd
      · rcases le_total d a with hda | had
        · rcases le_total d b with hdb | hbd
          · exact order_cabd r a b c d s lo hi hcr hac hba hdb h0d
          · exact order_cadb r a b c d s lo hi hcr hac hda hbd h0b
        · exact order_cdab r a b c d s lo hi hcr hdc had hba h0b
      · exact order_dcab r a b c d s lo hi hdr hcd hac hba h0b
  · rcases le_total c b with hcb | hbc
    · rcases le_total c a with hca | hac
      · rcases le_total d b with hdb | hbd
        · rcases le_total d a with hda | had
          · rcases le_total d c with hdc | hcd
            · exact order_bacd r a b c d s lo hi hbr hab hca hdc h0d
            · exact order_badc r a b c d s lo hi hbr hab hda hcd h0c
          · exact order_bdac r a b c d s lo hi hbr hdb had hca h0c
        · exact order_dbac r a b c d s lo hi hdr hbd hab hca h0c
      · rcases le_total d b with hdb | hbd
        · rcases le_total d c with hdc | hcd
          · rcases le_total d a with hda | had
            · exact order_bcad r a b c d s lo hi hbr hcb hac hda h0d
            · exact order_bcda r a b c d s lo hi hbr hcb hdc had h0a
          · exact order_bdca r a b c d s lo hi hbr hdb hcd hac h0a
        · exact order_dbca r a b c d s lo hi hdr hbd hcb hac h0a
    · rcases le_total d c with hdc | hcd
      · rcases le_total d b with hdb | hbd
        · rcases le_total d a with hda | had
          · exact order_cbad r a b c d s lo hi hcr hbc hab hda h0d
          · exact order_cbda r a b c d s lo hi hcr hbc hdb had h0a
        · exact order_cdba r a b c d s lo hi hcr hdc hbd hab h0a
      · exact order_dcba r a b c d s lo hi hdr hcd hbc hab h0a
#print axioms annulus
end Strong
namespace Strong
open Real

/-- Squared distances in edge order ij, ik, il, jk, jl, kl. -/
structure Edges where
  ij : ℝ
  ik : ℝ
  il : ℝ
  jk : ℝ
  jl : ℝ
  kl : ℝ

/-- Squared length of the zero-sum combination u i + v j + w k + z l,
expressed using the six squared distances. -/
def energy (e : Edges) (u v w z : ℝ) : ℝ :=
  -(u*v*e.ij + u*w*e.ik + u*z*e.il + v*w*e.jk + v*z*e.jl + w*z*e.kl)

def before (adj : Bool) (r : ℝ) (p : Four ℝ) : Edges :=
  if adj then ⟨200-r, 200, 200-p.a, 200-p.b, 200-p.d, 200-p.c⟩
         else ⟨200-r, 200-p.a, 200-p.c, 200-p.b, 200-p.d, 200⟩

def after (adj : Bool) (r : ℝ) (p : Four ℝ) : Edges :=
  if adj then ⟨200, 200-r, 200-p.a, 200-p.b, 200-p.c, 200-p.d⟩
         else ⟨200, 200-p.a, 200-p.b, 200-p.c, 200-p.d, 200-r⟩

noncomputable def source (adj : Bool) (r : ℝ) (p : Four ℝ) (X Y : ℝ) :=
  energy (before adj r p) (-X-Y/2) (X-Y/2) (Y/2) (Y/2)

noncomputable def target (adj : Bool) (o : Choice) (r : ℝ) (p : Four ℝ) (X Y : ℝ) :=
  let U := if o.2 then X else -X
  energy (after adj r p) (-U-Y/2) (U-Y/2) (if o.1 then Y else 0) (if o.1 then 0 else Y)

theorem expansion_identity (s : Bool) (o : Choice) (r : ℝ) (p : Four ℝ) (X Y : ℝ) :
    quad (gram s o r p) X Y =
      400000 * (target s o r p X Y - (103000/100000)*source s r p X Y) := by
  rcases o with ⟨x,y⟩
  cases s <;> cases x <;> cases y <;>
    simp only [gram,quad,target,source,before,after,energy,Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem strict_gap : (2*√3-√6)^2 < (103000:ℝ)/100000 := by
  have h : √3*√6 = 3*√2 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have ht := Real.sq_sqrt (show (0:ℝ) ≤ 3*6 by norm_num)
    nlinarith [Real.sqrt_nonneg (3*6),Real.sqrt_nonneg 2]
  have bound : (1414213:ℝ)/1000000 < √2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

/-- For every five-tuple of real deficits in the band, a single choice
strictly expands all nonzero vectors in the prescribed plane in edge coordinates. -/
theorem expansion (r a b c d : ℝ) (s : Bool) (lo : 7 ≤ r) (hi : r ≤ 36)
    (h0a : 0 ≤ a) (har : a ≤ r) (h0b : 0 ≤ b) (hbr : b ≤ r)
    (h0c : 0 ≤ c) (hcr : c ≤ r) (h0d : 0 ≤ d) (hdr : d ≤ r) :
    ∃ o, ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) →
      (103000/100000)*source s r ⟨a,b,c,d⟩ X Y < target s o r ⟨a,b,c,d⟩ X Y := by
  obtain ⟨o,ho⟩ := annulus r a b c d s lo hi h0a har h0b hbr h0c hcr h0d hdr
  refine ⟨o,?_⟩
  intro X Y h
  have ht := ho X Y h
  rw [expansion_identity] at ht
  linarith

#print axioms expansion
#print axioms strict_gap
end Strong
