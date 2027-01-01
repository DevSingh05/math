import Grid16Screen
/-! Finite subdivision of the five active coordinates. The three
passive coordinates remain continuous in every prism. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
variable {a h d e t x y u v p q α β r : ℝ}

lemma window_domain (w : Passage15.Window a h x y u p q v) :
    Domain a h (p-x) (q-y) (u+v) := by
  have m := w.cross
  have b := pow_lt_pow_left₀ w.upper (chord_pos m).le (by decide : (2:ℕ)≠0)
  rw [sq,length2] at b
  refine ⟨m.pos,⟨m.ph,by linarith only [w.altitude]⟩,m.l,m.b,?_,?_,add_pos m.pu m.pv,?_⟩
  · constructor <;> nlinarith only [b,sq_nonneg (q-y),sq_nonneg (u+v)]
  · constructor <;> nlinarith only [b,sq_nonneg (p-x),sq_nonneg (u+v)]
  nlinarith only [b,sq_nonneg (p-x),sq_nonneg (q-y)]

lemma pick (n : ℕ) (pn : 0<n) (z : ℝ) (pl : 0≤z) (ph : z≤n) :
    ∃ i : Fin n, (i.val:ℝ)≤z ∧ z ≤ (i.val:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (n:ℝ) z with h|h
    · exact ⟨⟨n,Nat.lt_succ_self _⟩,h,by simpa using ph⟩
    by_cases l : n=0
    · subst n;exact ⟨0,pl,by simpa using ph⟩
    obtain ⟨i,a,b⟩ := ih (Nat.pos_of_ne_zero l) h
    exact ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,a,b⟩

def bin {n : ℕ} (i : Fin n) (l w : ℝ) : I :=
  ⟨l+w*i.val/n,l+w*(i.val+1)/n⟩

lemma bin_cover {n : ℕ} (pn : 0<n) (l w : ℝ) (pw : 0<w)
    {x : ℝ} (lo : l≤x) (hi : x≤l+w) : ∃ i : Fin n, (bin i l w).has x := by
  have p : 0<(n:ℝ) := by exact_mod_cast pn
  have f : (x-l)*n/w≤n := by
    rw [div_le_iff₀ pw,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) p.le
  obtain ⟨i,a,b⟩ := pick n pn _ (div_nonneg (mul_nonneg (sub_nonneg.mpr lo) p.le) pw.le) f
  rw [le_div_iff₀ pw] at a
  rw [div_le_iff₀ pw] at b
  refine ⟨i,?_⟩
  simp only [I.has,bin]
  constructor
  · rw [←le_sub_iff_add_le',div_le_iff₀ p];linarith only [a]
  rw [←sub_le_iff_le_add',le_div_iff₀ p];linarith only [b]

abbrev Index (n : ℕ) := Fin 5 → Fin n

def cell {n : ℕ} (i : Index n) : Cell :=
  ⟨bin (i 0) 0 1,bin (i 1) 0 1,bin (i 2) (-8) 16,bin (i 3) (-8) 16,bin (i 4) 0 8⟩

theorem cover {n : ℕ} (pn : 0<n) (m : Domain a h d e t) :
    ∃ i : Index n, (cell i).contains a h d e t := by
  obtain ⟨A,o⟩ := bin_cover pn 0 1 (by norm_num) m.pos.1 (by simpa using m.pos.2)
  obtain ⟨H,k⟩ := bin_cover pn 0 1 (by norm_num) m.altitude.1.le (by simpa using m.altitude.2)
  obtain ⟨D,j⟩ := bin_cover pn (-8) 16 (by norm_num) m.dx.1 (by linarith only [m.dx.2])
  obtain ⟨E,b⟩ := bin_cover pn (-8) 16 (by norm_num) m.dy.1 (by linarith only [m.dy.2])
  obtain ⟨T,f⟩ := bin_cover pn 0 8 (by norm_num) m.total.1.le (by simpa using m.total.2)
  exact ⟨![A,H,D,E,T],o,k,j,b,f⟩

def Todo (n : ℕ) := ∀ i : Index n, (cell i).pending →
  ∀ a h d e t : ℝ, Domain a h d e t → (cell i).contains a h d e t →
  ∀ α β r : ℝ, unit α → unit β → 0<r → r<1 →
    Passage13.sufficient (point a h d e t α β r)

theorem subdivision_iff {n : ℕ} (pn : 0<n) :
    Passage5.Target ↔ Todo n := by
  constructor
  · intro target i _ a h d e t m _ α β r u v low high
    have g := insert m u v low high
    exact Passage13.four_parameters.mp target _ (Oblique14.full m.altitude.1 g.pu)
  intro solve
  apply Passage15.window_iff.mpr
  intro a h x y u p q v w
  have domain := window_domain w
  obtain ⟨i,b⟩ := cover pn domain
  by_cases bad : (cell i).pending
  · obtain ⟨α,β,r,f,g,l,z,hull⟩ := product w.cross
    rw [←hull]
    exact solve i bad _ _ _ _ _ domain b α β r f g l z
  have dim := Oblique14.full (x:=x) (y:=y) (p:=p) (q:=q) (a:=a) (v:=v)
    w.cross.ph w.cross.pu
  exact (Disk13.at_least dim (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (beats.le.trans (sound w b bad))
#print axioms cover
#print axioms subdivision_iff
end Five.Grid16
