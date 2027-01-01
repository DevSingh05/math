import Passage22
/-! Exact integer intervals of crossing indices for a fixed signed target. -/
noncomputable section
namespace Five.Intervals23
open Stencil22 (Tile test)
open Band22 (good start stop side)
open Bulk20 (Box)
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

structure Rule where
  b : ℕ
  c : ℕ
  y : ℕ
  swap : Bool
  order : Fin 3 → Fin 3
  bound : b≤128
  offset : c≤b

def Rule.tile (a : Rule) : Tile :=
  ⟨a.b/128,a.c/128,a.y/128,a.swap,a.order⟩
def excess (a : Rule) : ℕ := a.y+a.b-128

variable {n : ℕ} {a : Rule} {i j : Fin n}

def hit (a : Rule) (i j : Fin n) : Prop :=
  let M := 2*n
  let D := excess a
  if D=0 then True else
  if a.swap then
    0<a.c ∧ a.c<a.b ∧ i.val +
      max ((D*(j.val+1)+a.c-1)/a.c) ((D*(M-j.val)+(a.b-a.c)-1)/(a.b-a.c)) < M
  else
    i.val < a.c*(M-j.val-1)/D ∧
    M ≤ i.val+(a.b-a.c)*(M-j.val-1)/D

lemma ceil_cut {m v k i : ℕ} (pos : 0<v) (h : i+(k+v-1)/v<m) :
    k ≤ v*(m-i-1) := by
  have q : (k+v-1)/v < (m-i-1)+1 := by omega
  rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,one_mul,mul_comm (m-i-1)] at q
  omega

def bounds (a : Rule) (i j : Fin n) :=
  excess a*(i.val+1)≤a.c*(2*n-j.val-1) ∧
  excess a*(2*n-i.val)≤(a.b-a.c)*(2*n-j.val-1)

theorem integer (h : hit a i j) :
    if a.swap then bounds a j i else bounds a i j := by
  unfold hit at h
  dsimp only at h
  by_cases z : excess a=0
  · simp [bounds,z]
  rw [ite_eq_right z] at h
  split
  next sw =>
    rw [ite_eq_left sw] at h
    obtain ⟨c,d,q⟩ := h
    rw [add_max,max_lt_iff] at q
    exact ⟨ceil_cut c q.1,ceil_cut (Nat.sub_pos_of_lt d) q.2⟩
  next sw =>
    rw [ite_eq_right sw] at h
    obtain ⟨f,g⟩ := h
    have p := Nat.pos_of_ne_zero z
    have x : i.val+1≤a.c*(2*n-j.val-1)/excess a := f
    have y : 2*n-i.val ≤ (a.b-a.c)*(2*n-j.val-1)/excess a := by omega
    rw [Nat.le_div_iff_mul_le p,mul_comm] at x y
    exact ⟨x,y⟩

lemma local_bound (h : bounds a i j) : Band22.localCost a.tile i j := by
  have k : i.val<n := i.isLt
  have l : j.val<n := j.isLt
  have pn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have b : (a.b:ℝ)≤128 := by exact_mod_cast a.bound
  have c : (a.c:ℝ)≤a.b := by exact_mod_cast a.offset
  have d : (a.y:ℝ)+a.b-128 ≤ excess a := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show a.y+a.b ≤ excess a+128 by unfold excess;omega)
  have j0 : j.val≤2*n := by omega
  have x : 1≤2*n-j.val := by omega
  have q : i.val≤2*n := by omega
  have A := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have B := Nat.cast_le (α:=ℝ) |>.mpr h.2
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub x,Nat.cast_sub j0] at A
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub x,Nat.cast_sub j0,
    Nat.cast_sub q,Nat.cast_sub a.offset] at B
  push_cast at A B
  have u := mul_le_mul_of_nonneg_right d (show 0≤(i.val:ℝ)+1 by positivity)
  have v := mul_le_mul_of_nonneg_right d (show 0≤2*(n:ℝ)-i.val from sub_nonneg.mpr (by exact_mod_cast q))
  unfold Band22.localCost Rule.tile start stop
  dsimp only
  refine ⟨by positivity,by linarith,by positivity,by linarith,by positivity,?_,?_⟩
  · field_simp;linarith only [A,u]
  field_simp;linarith only [B,v]

theorem sound (h : hit a i j) : good a.tile i j := by
  have v := integer h
  unfold good
  change if a.swap then _ else _
  split at v
  next h => rw [ite_eq_left h];exact local_bound v
  next h => rw [ite_eq_right h];exact local_bound v

theorem covered {b : Box} {j : Fin n} {w R S : ℝ}
    (o : R^2+S^2=1) (pw : 0<w) (f : w≤Band22.floor b R S)
    (z : ∀ s : ℝ, s^2=1 → ∃ rules : Finset Rule,
      (∀ a∈rules, test b w R S s a.tile) ∧ ∀ i, ∃ a∈rules, hit a i j) :
    side b j := by
  refine ⟨w,R,S,o,pw,f,?_⟩
  intro i s hs
  obtain ⟨rules,ok,p⟩ := z s hs
  obtain ⟨a,u,v⟩ := p i
  exact ⟨a.tile,sound v,ok a u⟩

#print axioms integer
#print axioms sound
#print axioms covered
end Five.Intervals23
