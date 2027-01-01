import Height22
/-! A finite grid on the folded square with one new horizontal
direction permitted on each height band. -/
noncomputable section
namespace Five.Band22
open Tetra FourVertex Real Chord15 Oblique14
open Height22 (height scan)
open Bulk20 (Box)
open Stencil22 (Tile admissible)
open Select21 (width)
set_option maxHeartbeats 4300000
set_option maxRecDepth 26000

def start {n : ℕ} (i : Fin n) : ℝ := (i.val:ℝ)/(2*n)
def stop {n : ℕ} (i : Fin n) : ℝ := ((i.val:ℝ)+1)/(2*n)
def part {n : ℕ} (i : Fin n) (x : ℝ) := start i≤x ∧ x≤stop i

def localCost {n : ℕ} (m : Tile) (i j : Fin n) :=
  0≤m.b ∧ m.b≤1 ∧ 0≤m.c ∧ m.c≤m.b ∧ 0≤m.y ∧
  (m.y+m.b-1)*stop i ≤ (1-stop j)*m.c ∧
  (m.y+m.b-1)*(1-start i) ≤ (1-stop j)*(m.b-m.c)

def good {n : ℕ} (m : Tile) (i j : Fin n) :=
  if m.swap then localCost m j i else localCost m i j

def floor (b : Box) (R S : ℝ) :=
  let r := (|R|+|S|)*b.r
  max |R| (max (|b.a*R+b.h*S|-r) (|(b.a-1)*R+b.h*S|-r))

def side {n : ℕ} (b : Box) (j : Fin n) :=
  ∃ w R S, R^2+S^2=1 ∧ 0<w ∧ w≤floor b R S ∧
    ∀ i : Fin n, ∀ s : ℝ, s^2=1 → ∃ m, good m i j ∧ Stencil22.test b w R S s m

def adaptive (b : Box) := ∃ n : ℕ, 0<n ∧ ∀ j : Fin n, side b j

def fixed (b : Box) :=
  ∃ w R S, R^2+S^2=1 ∧ 0<w ∧ w≤floor b R S ∧ Stencil22.wins b w R S

variable {a h x y u p q v d e t X r R S : ℝ} {b : Box} {n : ℕ} {i j : Fin n} {m : Tile}

lemma choose (pn : 0<n) (l : 0≤X) (h : X≤1/2) : ∃ i : Fin n,part i X := by
  have p : 0<(n:ℝ) := by exact_mod_cast pn
  have z : 0<(2:ℝ)*n := by positivity
  obtain ⟨i,g,k⟩ := Grid16.pick n pn (X*(2*n)) (mul_nonneg l z.le)
    (by linarith only [mul_le_mul_of_nonneg_right h p.le])
  exact ⟨i,(div_le_iff₀ z).mpr g,(le_div_iff₀ z).mpr k⟩

lemma interval (l : part i X) : 0≤X ∧ X≤1/2 := by
  have p : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have z : 0<(2:ℝ)*n := by positivity
  have b : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
  exact ⟨le_trans (by unfold start;positivity) l.1,l.2.trans ((div_le_iff₀ z).mpr (by linarith))⟩

lemma fees (g : localCost m i j) (l : part i X) (h : part j r) :
    (m.y+m.b-1)*X ≤ (1-r)*m.c ∧
    (m.y+m.b-1)*(1-X) ≤ (1-r)*(m.b-m.c) := by
  obtain ⟨_,_,c,u,_,a,d⟩ := g
  have v := sub_nonneg.mpr u
  have q := sub_le_sub_left h.2 1
  rcases le_total 0 (m.y+m.b-1) with w|w
  · exact ⟨(mul_le_mul_of_nonneg_left l.2 w).trans (a.trans (mul_le_mul_of_nonneg_right q c)),
      (mul_le_mul_of_nonneg_left (sub_le_sub_left l.1 1) w).trans
        (d.trans (mul_le_mul_of_nonneg_right q v))⟩
  have e := interval l
  have f := interval h
  have k : 0≤1-r := by linarith only [f]
  exact ⟨(mul_nonpos_of_nonpos_of_nonneg w e.1).trans (mul_nonneg k c),
     (mul_nonpos_of_nonpos_of_nonneg w (by linarith only [e] : 0≤1-X)).trans (mul_nonneg k v)⟩

lemma fit (g : good m i j) (l : part i X) (h : part j r) : admissible m X r := by
  unfold good at g
  unfold admissible
  cases e : m.swap
  · simp only [e,Bool.false_eq_true,ite_false] at g ⊢
    exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,fees g l h⟩
  simp only [e,ite_true] at g ⊢
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,fees g h l⟩

lemma available (w : Bulk20.contains b a h d e t) : floor b R S≤width a h R S := by
  have g (v : ℝ) :
      |(b.a-v)*R+b.h*S|-(|R|+|S|)*b.r ≤ |(a-v)*R+h*S| := by
    have j : (b.a-v)*R+b.h*S=((a-v)*R+h*S)-((a-b.a)*R+(h-b.h)*S) := by ring
    have x := mul_le_mul_of_nonneg_right w.1 (abs_nonneg R)
    have y := mul_le_mul_of_nonneg_right w.2.1 (abs_nonneg S)
    rw [j]
    have l := abs_add_le ((a-b.a)*R) ((h-b.h)*S)
    rw [abs_mul,abs_mul] at l
    linarith only [x,y,l,abs_sub ((a-v)*R+h*S) ((a-b.a)*R+(h-b.h)*S)]
  exact max_le_max le_rfl (max_le_max (by simpa only [sub_zero] using g 0) (g 1))

theorem placement (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b ∨ fixed b) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  rcases ok with ⟨n,pn,k⟩|⟨w,R,S,o,pw,l,f⟩
  · obtain ⟨rl,rh⟩ := Height22.limits c.pu c.pv
    obtain ⟨j,m⟩ := choose pn rl rh
    obtain ⟨w,R,S,o,pw,l,f⟩ := k j
    apply Height22.pose c o loc pw (l.trans (available loc))
    intro s e X xl xh
    obtain ⟨i,t⟩ := choose pn xl xh
    obtain ⟨u,h,r⟩ := f i s e
    exact ⟨u,fit h t m,r⟩
  exact Panel22.uniform c o loc pw (l.trans (available loc)) f

theorem lower (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b ∨ fixed b) :
    Grid16.trial < number (hull (family a h x y u p q v)) :=
  Lift19.lower (Oblique14.full c.ph c.pu) Grid16.tpos (placement c loc ok)
#print axioms fit
#print axioms available
#print axioms placement
#print axioms lower
end Five.Band22
