import SpikeDyadic
import SpikeChecks

noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def ve (m : ℝ) (t : Tri Cub) (y : ℝ) :=
  mix y (Cub.value m t.x) (Cub.value m t.y) (Cub.value m t.z)
def gev (m : ℝ) (g : Net Cub) (x y : ℝ) :=
  mix x (ve m g.x y) (ve m g.y y) (ve m g.z y)
def Good (m : ℝ) (c : Pack Cub) : Prop :=
  ∀ x y, unit x → unit y →
    criterion (gev m c.x x y) (gev m c.y x y) (gev m c.z x y)

theorem weighted {t h a b c x y z : ℝ} (ht : unit t)
    (ha : a ≤ h*x) (hb : b ≤ h*y) (hc : c ≤ h*z) :
    mix t a b c ≤ h * mix t x y z := by
  have pos : 0 ≤ 2*t*(1-t) :=
    mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left hb pos, mul_le_mul_of_nonneg_left hc (sq_nonneg t)]

theorem lower_vec {m : ℝ} (h : Root m) (v : Tri Cub) (y : ℝ) (hy : unit y) :
    vval (Tri.fmap Cub.lower v) y ≤ (Cub.den:ℝ)^2 * ve m v y :=
  weighted hy (Cub.value_lower h _) (Cub.value_lower h _) (Cub.value_lower h _)

theorem lower_grid {m : ℝ} (h : Root m) (g : Net Cub) (x y : ℝ) (hx : unit x) (hy : unit y)
    (p : 0 ≤ eval (mapNet Cub.lower g) x y) :
    0 ≤ gev m g x y := by
  have a : eval (mapNet Cub.lower g) x y ≤ (Cub.den:ℝ)^2 * gev m g x y :=
    weighted hx (lower_vec h _ _ hy) (lower_vec h _ _ hy) (lower_vec h _ _ hy)
  exact nonneg_of_mul_nonneg_right (p.trans a) (by norm_num [Cub.den])

theorem certified {m : ℝ} (h : Root m) (c : Pack Cub) (p : certify c = true) :
    Good m c := by
  intro x y hx hy
  have g := verifier_sound 20 (Tri.fmap (mapNet Cub.lower) c) _ _ hx.1 hx.2 hy.1 hy.2 p
  rcases g with g|⟨g1,g2⟩
  · exact .inl (lower_grid h c.z x y hx hy g)
  · exact .inr ⟨lower_grid h c.x x y hx hy g1,lower_grid h c.y x y hx hy g2⟩

def pivot (m : ℝ) := (4-2*m)/(4-m)
def interval (m : ℝ) (hi : Bool) (y : ℝ) :=
  if hi then pivot m + (1-pivot m)*y else pivot m*y

theorem refocus (m : ℝ) (f : Tri Cub → Tri Cub) (g : Net Cub) (x y : ℝ) :
    gev m (turn f g) y x =
      mix x (ve m (f g.x) y) (ve m (f g.y) y) (ve m (f g.z) y) := by
  simp only [turn,gev,ve,mix]
  ring

theorem cut1 {m : ℝ} (h : Root m) (hi : Bool) (v : Tri Cub) (y : ℝ) :
    ve m (cut hi v) y = (4-m)^2*ve m v (interval m hi y) := by
  have hp : (4-m) ≠ 0 := h.den_pos.ne'
  have hq : Cub.value m (⟨4,-2,0⟩ : Cub) = 4-2*m := by norm_num [Cub.value]; ring
  have hr : Cub.value m Cub.root = m := by simp [Cub.value,Cub.root]
  cases hi <;>
    simp only [ve,mix,cut,Bool.false_eq_true,ite_false,ite_true,Cub.value_sc,Cub.value_add,
      Cub.value_mul h,hq,hr,interval,pivot,Int.cast_ofNat] <;>
    field_simp <;> ring

theorem cut2 {m : ℝ} (h : Root m) (hi : Bool) (g : Net Cub) (x y : ℝ) :
    gev m (turn (cut hi) g) y x = (4-m)^2 * gev m g x (interval m hi y) := by
  rw [refocus]
  simp only [cut1 h,gev,mix]
  ring

theorem undo {m : ℝ} (r : Root m) (hi : Bool) (c : Pack Cub) (x y : ℝ)
    (h : Good m (part hi c)) (hx : unit x) (hy : unit y) :
    criterion (gev m c.x x (interval m hi y)) (gev m c.y x (interval m hi y))
       (gev m c.z x (interval m hi y)) := by
  have z := h y x hy hx
  simp only [criterion,part,Tri.fmap,cut2 r] at z
  have sq := sq_pos_of_pos r.den_pos
  rcases z with z|⟨ha,hb⟩
  · exact .inl (nonneg_of_mul_nonneg_right z sq)
  · exact .inr ⟨nonneg_of_mul_nonneg_right ha sq,nonneg_of_mul_nonneg_right hb sq⟩

theorem glue {m : ℝ} (r : Root m) (c : Pack Cub)
    (lo : Good m (part false c)) (hi : Good m (part true c)) :
    Good m c := by
  intro x y hx hy
  have hp : 0 < pivot m := div_pos (by linarith [r.hi]) r.den_pos
  have hq : 0 < 1-pivot m := sub_pos.mpr ((div_lt_one r.den_pos).mpr (by linarith [r.lo]))
  by_cases h : y ≤ pivot m
  · let t := y/pivot m
    have t0 : 0 ≤ t := div_nonneg hy.1 hp.le
    have t1 : t ≤ 1 := (div_le_one hp).mpr h
    have ht : interval m false t = y := by
      change pivot m*(y/pivot m)=y
      exact mul_div_cancel₀ y hp.ne'
    rw [← ht]
    exact undo r false c x t lo hx ⟨t0,t1⟩
  · let t := (y-pivot m)/(1-pivot m)
    have t0 : 0 ≤ t := div_nonneg (by linarith) hq.le
    have t1 : t ≤ 1 := (div_le_one hq).mpr (by linarith [hy.2])
    have ht : interval m true t = y := by
      change pivot m+(1-pivot m)*((y-pivot m)/(1-pivot m))=y
      rw [mul_div_cancel₀ _ hq.ne']
      ring
    rw [← ht]
    exact undo r true c x t hi hx ⟨t0,t1⟩

theorem transfer {m : ℝ} (r : Root m) (f : Pack Cub → Bool)
    (hyp : ∀ c, f c = true → Good m c) (v : Pack Cub) (h : both f v = true) : Good m v :=
  glue r v (hyp _ (Bool.and_eq_true _ _ |>.mp h).1)
         (hyp _ (Bool.and_eq_true _ _ |>.mp h).2)

theorem all_signs {m : ℝ} (r : Root m) (t : Pattern) (ht : t ∈ regularList ++ splitList) :
    Good m (compute t) := by
  rcases List.mem_append.mp ht with h|h
  · exact certified r _ (List.all_eq_true.mp testSuccess t h)
  · exact transfer r _ (transfer r _ (certified r)) _ (List.all_eq_true.mp testCutSuccess t h)

#print axioms all_signs
end Tetra.Spike
