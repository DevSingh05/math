import Select21
/-! A single rational view covers a closed range of total heights and
independent coordinates of the apex and the pole displacement. -/
noncomputable section
namespace Five.Range21
open Tetra FourVertex Real Oblique14 Chord15
set_option maxHeartbeats 4900000
set_option maxRecDepth 34000
variable {a h x y u p q v r t L U W D Z : ℝ}

structure Safe (L U W D Z : ℝ) : Prop where
  low : Z≤1/1.00722384
  left : W+U*Z+D≤1/1.00722384
  right : (1-L)*Z+D≤1/1.00722384
  room : W+Z≤1/1.00722384 ∨
    (2*W+Z+U*Z+D≤2*(1/1.00722384) ∧ W+Z+(1-L)*Z≤2*(1/1.00722384))

theorem whole (m : Cross a h x y u p q v) (row : r^2+t^2=1) (lo : L≤a) (hi : a≤U)
    (width : Select21.width a h r t ≤ W) (drift : |(p-x)*r+(q-y)*t| ≤ D)
    (height : (u+v)/h ≤ Z) (safe : Safe L U W D Z) :
    Panel21.separate (family a h x y u p q v) 1.00722384 (u+v) := by
  have ph := m.ph.le
  have pt := (add_pos m.pu m.pv).le
  have ht := (div_le_iff₀ m.ph).mp height
  have A := mul_le_mul hi ht pt (m.pos.1.trans hi)
  have J := mul_le_mul (sub_le_sub_left lo 1) ht pt (sub_nonneg.mpr (lo.trans m.pos.2))
  have wh : 0≤W := (abs_nonneg r).trans ((le_max_left _ _).trans width)
  apply Select21.separated (r:=r) (t:=t) (B:=h*W) (G:=h*D) (C:=h*(1/1.00722384))
    m (by norm_num)
  refine ⟨row,mul_le_mul_of_nonneg_left width ph,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos m.ph];exact mul_le_mul_of_nonneg_left drift ph
  case refine_3 => rw [mul_left_comm,show (1.00722384:ℝ)*(1/1.00722384)=1 by norm_num,mul_one]
  refine ⟨mul_nonneg ph wh,mul_nonneg m.pos.1 pt,mul_nonneg (sub_nonneg.mpr m.pos.2) pt,
    by ring,?_,?_,?_,?_⟩
  · linarith only [ht,mul_le_mul_of_nonneg_left safe.low ph]
  · linarith only [A,mul_le_mul_of_nonneg_left safe.left ph]
  · linarith only [J,mul_le_mul_of_nonneg_left safe.right ph]
  rcases safe.room with z|⟨k,j⟩
  · exact Or.inl (by linarith only [ht,mul_le_mul_of_nonneg_left z ph])
  right
  constructor
  · linarith only [ht,A,mul_le_mul_of_nonneg_left k ph]
  linarith only [ht,J,mul_le_mul_of_nonneg_left j ph]

lemma line {s x l b w M : ℝ} (lo : l≤x) (hi : x≤b)
    (left : |l*s+w|≤M) (right : |b*s+w|≤M) : |x*s+w|≤M := by
  rw [abs_le] at left right ⊢
  rcases le_total 0 s with f|f
  · exact ⟨left.1.trans (add_le_add_left (mul_le_mul_of_nonneg_right lo f) _),
      (add_le_add_left (mul_le_mul_of_nonneg_right hi f) _).trans right.2⟩
  exact ⟨right.1.trans (add_le_add_left (mul_le_mul_of_nonpos_right hi f) _),
    (add_le_add_left (mul_le_mul_of_nonpos_right lo f) _).trans left.2⟩

structure Ends (l b c d r t M : ℝ) : Prop where
  ll : |l*r+c*t|≤M
  lr : |l*r+d*t|≤M
  rl : |b*r+c*t|≤M
  rr : |b*r+d*t|≤M

lemma Ends.bound {l b c d M : ℝ} (m : Ends l b c d r t M)
    (i : l≤x ∧ x≤b) (j : c≤y ∧ y≤d) : |x*r+y*t|≤M := by
  apply line i.1 i.2
  · rw [add_comm];apply line j.1 j.2
    · rw [add_comm];exact m.ll
    rw [add_comm];exact m.lr
  rw [add_comm];apply line j.1 j.2
  · rw [add_comm];exact m.rl
  rw [add_comm];exact m.rr

structure Label (L U H K F I M N R r t W D Z : ℝ) : Prop where
  row : r^2+t^2=1
  edge : |r|≤W
  apex : Ends L U H K r t W
  other : Ends (L-1) (U-1) H K r t W
  drift : Ends F I M N r t D
  pos : 0≤Z
  height : R≤Z*H
  safe : Safe L U W D Z

theorem closed {H K F I M N R : ℝ} (g : Label L U H K F I M N R r t W D Z)
    (m : Cross a h x y u p q v) (b : L≤a ∧ a≤U) (c : H≤h ∧ h≤K)
    (dx : F≤p-x ∧ p-x≤I) (dy : M≤q-y ∧ q-y≤N) (z : u+v≤R) :
    Panel21.separate (family a h x y u p q v) 1.00722384 (u+v) := by
  refine whole m g.row b.1 b.2 ?_ (g.drift.bound dx dy) ((div_le_iff₀ m.ph).mpr ?_) g.safe
  · exact max_le g.edge (max_le (g.apex.bound b c)
      (g.other.bound ⟨sub_le_sub_right b.1 1,sub_le_sub_right b.2 1⟩ c))
  exact z.trans (g.height.trans (mul_le_mul_of_nonneg_left c.1 g.pos))

/-- Zero-based record 977296 of the retained separated-view labels.
The simple width-plus-height bound fails on its full interval. -/
theorem example_label :
    Label (118/256) (119/256) (211/256) (212/256) (3/16) (4/16) (6/16) (7/16) (3/32)
      (-4736/5465) (2727/5465) (307923/349760) (4881/87440) (24/211) ∧
    1/1.00722384 < (307923:ℝ)/349760+24/211 := by
  refine ⟨⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,
    ⟨?_,?_,?_,Or.inr ⟨?_,?_⟩⟩⟩,?_⟩ <;> norm_num [abs_le]

theorem example_box (m : Cross a h x y u p q v)
    (b : 118/256≤a ∧ a≤119/256) (c : 211/256≤h ∧ h≤212/256)
    (dx : 3/16≤p-x ∧ p-x≤4/16) (dy : 6/16≤q-y ∧ q-y≤7/16) (z : u+v≤3/32) :
    Panel21.separate (family a h x y u p q v) 1.00722384 (u+v) :=
  closed example_label.1 m b c dx dy z
#print axioms whole
#print axioms closed
#print axioms example_label
#print axioms example_box
end Five.Range21
