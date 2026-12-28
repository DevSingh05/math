import FarReal
namespace Tetra.Far
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
noncomputable section

theorem mix_bil {s : Cell} {x : Gap}
    (w : J → ℝ) (sw : ∑ r, w r = 1)
    (vx : ∀ k, x k = ∑ r, w r * decode (s r) k) (a b : Row) :
    bil (lengths x) a b = ∑ r, w r * bil (lengths (decode (s r))) a b := by
  simp only [bil,mul_neg,Finset.sum_neg_distrib]
  congr 1
  simp_rw [mix_lengths w sw vx, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r i => ∑ j, w r * (a i*b j*lengths (decode (s r)) i j))]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem mix_gain (price : ℤ) {s : Cell} {x : Gap}
    (w : J → ℝ) (sw : ∑ r, w r = 1)
    (vx : ∀ k, x k = ∑ r, w r * decode (s r) k) (M : I → Row) (a : Row) :
    gain price (lengths x) M a a = ∑ r, w r * gain price (lengths (decode (s r))) M a a := by
  unfold gain
  rw [mix_bil w sw vx,mix_bil w sw vx]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

theorem convex_neg (w v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (h : ∀ i, v i < 0) : (∑ i, w i * v i) < 0 := by
  have hp : ∃ i, 0 < w i := by
    by_contra! bad
    have wz : ∀ i, w i = 0 := fun i => le_antisymm (bad i) (hw i)
    simp [wz] at sw
  obtain ⟨i,hi⟩ := hp
  exact Finset.sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (h k).le)
    ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg hi (h _)⟩

theorem convex_pos (w v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (h : ∀ i, 0 < v i) : 0 < ∑ i, w i * v i := by
  simpa using convex_neg w (fun i => -v i) hw sw (fun i => neg_neg_of_pos (h i))

theorem exclude_cell {s : Cell} {x : Gap} (hx : InCell s x)
    {p : W} (h : leaf s (.exclude p)) : Impossible (lengths x) := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  obtain ⟨hp,hn⟩ := h
  refine ⟨rv p, by simp [cast_sum,hp], ?_⟩
  change bil (lengths x) (rv p) (rv p) / 2 < 0
  rw [mix_bil w sw vx]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply convex_neg _ _ hw sw
  intro i
  have hi : (inner (table (s i)) p p : ℝ) < 0 := by exact_mod_cast hn i
  rw [cast_inner] at hi
  exact neg_of_mul_neg_right hi den.le

/-- Each expansion leaf selects its own squared scale. -/
def StrongGain (e : Edges) (a : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ (1014612:ℝ)/1000000+(1-a)/20 ≤ Real.sqrt k ∧ Expands e k

theorem floor_mix {s : Cell} {x : Gap} (hx : InCell s x)
    (b : ℤ) (r : K) (h : ∀ i, b^2*D ≤ (D-s i r)*10000^2) :
    ((b:ℝ)/10000)^2 ≤ 1-x r := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  have bd (i : J) : decode (s i) r ≤ 1-((b:ℝ)/10000)^2 := by
    have q : (b:ℝ)^2*D ≤ ((D:ℝ)-s i r)*10000^2 := by exact_mod_cast h i
    unfold decode
    apply (div_le_iff₀ den).mpr
    linarith only [q]
  have sum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bd i) (hw i))
  rw [← Finset.sum_mul,sw,one_mul,← vx] at sum
  linarith

theorem scale_ok {s : Cell} {x : Gap} (hx : InCell s x)
    {b price : ℤ} (okP : priceOK b price) (okB : ∀ i, floorOK b (s i))
    (a : ℝ) (pa : 0 ≤ a) (ha : x 0 = 1-a^2 ∨ x 4 = 1-a^2) :
    (1014612:ℝ)/1000000 + (1-a)/20 ≤ Real.sqrt ((price:ℝ)/160000) := by
  have low : ((b:ℝ)/10000)^2 ≤ a^2 := by
    rcases ha with l|l
    · linarith only [floor_mix hx b 0 (fun i => (okB i).1),l]
    · linarith only [floor_mix hx b 4 (fun i => (okB i).2),l]
  have la : (b:ℝ)/10000 ≤ a := by nlinarith only [low,pa]
  have cert : (160000:ℝ)*(1014612+5*(10000-(b:ℝ)))^2 ≤ (price:ℝ)*1000000^2 := by
    exact_mod_cast okP.2
  have upper : ((1014612:ℝ)/1000000+(1-(b:ℝ)/10000)/20)^2 ≤ (price:ℝ)/160000 := by
    linarith only [cert]
  have sr := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_sq_eq_abs] at sr
  exact le_trans (by linarith only [la] :
    (1014612:ℝ)/1000000 + (1-a)/20 ≤ (1014612:ℝ)/1000000+(1-(b:ℝ)/10000)/20)
    ((le_abs_self _).trans sr)

theorem gain_cell {s : Cell} {x : Gap} (hx : InCell s x)
    {lo price : ℤ} {m : A} {p q : W} (h : leaf s (.gain lo price m p q))
    (a : ℝ) (pa : 0 ≤ a) (ha : x 0 = 1-a^2 ∨ x 4 = 1-a^2) : StrongGain (lengths x) a := by
  obtain ⟨okP,okB,hm,hp,hq,hn⟩ := h
  have pp : 0 < (price:ℝ) := by exact_mod_cast okP.1
  refine ⟨(price:ℝ)/160000,by positivity,scale_ok hx okP okB a pa ha,?_⟩
  obtain ⟨w,hw,sw,vx⟩ := hx
  refine ⟨rm m,rv p,rv q,fun i => cast_bary m i (hm i),by simp [cast_sum,hp],
    by simp [cast_sum,hq],?_⟩
  intro u v nz
  let z := lin (rv p) (rv q) u v
  have ht : 0 < gain price (lengths x) (rm m) z z := by
    rw [mix_gain price w sw vx]
    exact convex_pos _ _ hw sw (fun i => corner price m p q _ (hn i) u v nz)
  change (price:ℝ)/160000*(bil (lengths x) z z / 2) <
    bil (lengths x) (push (rm m) z) (push (rm m) z) / 2
  unfold gain at ht
  linarith only [ht]

def bound (x y t : ℝ) := 3/4 - (x+y)/2 - (x-y)*t/2 + t*t/4 - 1/16
theorem cast_low {a b t : ℤ} (h : low a b t) :
    bound ((a:ℝ)/D) ((b:ℝ)/D) ((t:ℝ)/100000) < 0 := by
  unfold low at h
  have hh : 11*(D:ℝ)*100000^2 - 8*((a:ℝ)+b)*100000^2 -
         8*((a:ℝ)-b)*t*100000 + 4*(t:ℝ)*t*D < 0 := by exact_mod_cast h
  unfold bound
  have dp := den
  field_simp
  linarith only [hh]

theorem thin_one {s : Cell} {x : Gap} (hx : InCell s x)
    (a b : K) (t : ℤ) (h : ∀ i, low (s i a) (s i b) t) :
    1-x a - ((1+(1-x a)-(1-x b))/2)^2 < 1/16 := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  let u := (t:ℝ)/100000
  have hv : bound (x a) (x b) u = ∑ i, w i * bound (decode (s i) a) (decode (s i) b) u := by
    have h' (i : J) :
        w i * bound (decode (s i) a) (decode (s i) b) u =
          w i * (3/4+u*u/4-1/16) - (w i * decode (s i) a) * ((1+u)/2) -
            (w i * decode (s i) b) * ((1-u)/2) := by unfold bound; ring
    simp_rw [h',Finset.sum_sub_distrib,← Finset.sum_mul, sw, ← vx]
    unfold bound; ring
  have hz : bound (x a) (x b) u < 0 := by
    rw [hv]
    exact convex_neg _ _ hw sw (fun i => cast_low (h i))
  unfold bound at hz
  nlinarith only [hz,sq_nonneg (x a-x b-u)]

theorem thin_cell {s : Cell} {x : Gap} (hx : InCell s x)
    {u v : ℤ} (h : leaf s (.thin u v)) : Thin (lengths x) := by
  intro i hi
  rcases hi with rfl|rfl
  · exact thin_one hx 0 2 u (fun j => (h j).1)
  · exact thin_one hx 1 3 v (fun j => (h j).2)

theorem interpret {s : Cell} {x : Gap} (h : Valid s) (hx : InCell s x)
    (a : ℝ) (pa : 0 ≤ a) (ha : x 0 = 1-a^2 ∨ x 4 = 1-a^2) :
    Thin (lengths x) ∨ Impossible (lengths x) ∨ StrongGain (lengths x) a := by
  induction h with
  | @finish s w h =>
    cases w with
    | thin u v => exact Or.inl (thin_cell hx h)
    | exclude p => exact Or.inr (Or.inl (exclude_cell hx h))
    | gain lo price m p q => exact Or.inr (Or.inr (gain_cell hx h a pa ha))
  | bisect i j ne eq _ _ hl hr =>
    exact (divide ne eq hx).elim hl hr
end
end Tetra.Far
