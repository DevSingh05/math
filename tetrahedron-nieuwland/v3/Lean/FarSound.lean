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
  ∃ k : ℝ, 0 < k ∧ (1014612:ℝ)/1000000+(1-a)*51731/1000000 ≤ Real.sqrt k ∧ Expands e k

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
    (1014612:ℝ)/1000000 + (1-a)*51731/1000000 ≤ Real.sqrt ((price:ℝ)/160000) := by
  have low : ((b:ℝ)/10000)^2 ≤ a^2 := by
    rcases ha with l|l
    · linarith only [floor_mix hx b 0 (fun i => (okB i).1),l]
    · linarith only [floor_mix hx b 4 (fun i => (okB i).2),l]
  have la : (b:ℝ)/10000 ≤ a := by nlinarith only [low,pa]
  have cert : (160000:ℝ)*(10146120000+51731*(10000-(b:ℝ)))^2 ≤ (price:ℝ)*10000000000^2 := by
    exact_mod_cast okP.2
  have upper : ((1014612:ℝ)/1000000+(1-(b:ℝ)/10000)*51731/1000000)^2 ≤ (price:ℝ)/160000 := by
    linarith only [cert]
  have sr := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_sq_eq_abs] at sr
  exact le_trans (by linarith only [la] :
    (1014612:ℝ)/1000000 + (1-a)*51731/1000000 ≤ (1014612:ℝ)/1000000+(1-(b:ℝ)/10000)*51731/1000000)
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

def bound (x y t : ℝ) := 3/4 - (x+y)/2 - (x-y)*t/2 + t*t/4 - 36/625
theorem cast_low {a b t : ℤ} (h : low a b t) :
    bound ((a:ℝ)/D) ((b:ℝ)/D) ((t:ℝ)/100000) < 0 := by
  unfold low at h
  have hh : 1731*(D:ℝ)*100000^2 - 1250*((a:ℝ)+b)*100000^2 -
         1250*((a:ℝ)-b)*t*100000 + 625*(t:ℝ)*t*D < 0 := by exact_mod_cast h
  unfold bound
  have dp := den
  field_simp
  linarith only [hh]

theorem thin_one {s : Cell} {x : Gap} (hx : InCell s x)
    (a b : K) (t : ℤ) (h : ∀ i, low (s i a) (s i b) t) :
    1-x a - ((1+(1-x a)-(1-x b))/2)^2 < 36/625 := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  let u := (t:ℝ)/100000
  have hv : bound (x a) (x b) u = ∑ i, w i * bound (decode (s i) a) (decode (s i) b) u := by
    have h' (i : J) :
        w i * bound (decode (s i) a) (decode (s i) b) u =
          w i * (3/4+u*u/4-36/625) - (w i * decode (s i) a) * ((1+u)/2) -
            (w i * decode (s i) b) * ((1-u)/2) := by unfold bound; ring
    simp_rw [h',Finset.sum_sub_distrib,← Finset.sum_mul, sw, ← vx]
    unfold bound; ring
  have hz : bound (x a) (x b) u < 0 := by
    rw [hv]
    exact convex_neg _ _ hw sw (fun i => cast_low (h i))
  unfold bound at hz
  nlinarith only [hz,sq_nonneg (x a-x b-u)]

def Narrow (e : Edges) : Prop := ∀ i : I, i = 2 ∨ i = 3 →
  e 0 i - ((1+e 0 i-e 1 i)/2)^2 < 36/625

theorem thin_cell {s : Cell} {x : Gap} (hx : InCell s x)
    {u v : ℤ} (h : leaf s (.thin u v)) : Narrow (lengths x) := by
  intro i hi
  rcases hi with rfl|rfl
  · exact thin_one hx 0 2 u (fun j => (h j).1)
  · exact thin_one hx 1 3 v (fun j => (h j).2)

/-- With B as pole, AC, AD and CD form the small base. -/
def Neighborhood (e : Edges) : Prop :=
  0.99 ≤ e 1 2 ∧ 0.99 ≤ e 1 3 ∧ 0.280725 ≤ e 0 2 ∧ 0.280725 ≤ e 2 3 ∧
  (e 0 2 ≤ 0.300724 ∨ e 0 3 ≤ 0.300724 ∨ e 2 3 ≤ 0.300724) ∧
  e 0 3 ≤ e 0 2 + 0.01 ∧ e 2 3 ≤ e 0 2 + 0.01 ∧
  e 0 2 ≤ e 2 3 + 0.01 ∧ e 0 3 ≤ e 2 3 + 0.01

theorem mix_diff {s : Cell} {x : Gap} (hx : InCell s x)
    (a b : K) (h : ∀ j, 100*(s j a-s j b) ≤ D) :
    x a ≤ x b + 0.01 := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  have bound (j : J) : decode (s j) a - decode (s j) b ≤ 0.01 := by
    have h' : 100*((s j a : ℝ)-s j b) ≤ D := by exact_mod_cast h j
    unfold decode
    rw [← sub_div,div_le_iff₀ den]
    linarith only [h']
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (bound j) (hw j))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sw,one_mul,← vx] at total
  linarith only [total]

theorem mix_le {s : Cell} {x : Gap} (hx : InCell s x) (a : K) (b : ℝ)
    (h : ∀ j, (s j a : ℝ) ≤ b*D) : x a ≤ b := by
  obtain ⟨w,hw,sw,vx⟩ := hx
  have le (j : J) : decode (s j) a ≤ b := (div_le_iff₀ den).mpr (h j)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (le j) (hw j))
  rwa [← Finset.sum_mul,sw,one_mul,← vx] at total

theorem patch_cell {s : Cell} {x : Gap} (hx : InCell s x)
    (h : leaf s .localFit) : Neighborhood (lengths x) := by
  obtain ⟨a,ha,good⟩ : ∃ a : K, (a = 0 ∨ a = 1 ∨ a = 4) ∧ ∀ j, patchAt a (s j) := by
    change (∀ j, patchAt 0 (s j)) ∨ (∀ j, patchAt 1 (s j)) ∨ (∀ j, patchAt 4 (s j)) at h
    rcases h with h|h|h
    · exact ⟨0,.inl rfl,h⟩
    · exact ⟨1,.inr (.inl rfl),h⟩
    · exact ⟨4,.inr (.inr rfl),h⟩
  have p : x 2 ≤ 0.01 := mix_le hx 2 _ (fun j => by
    have c : 100*(s j 2 : ℝ) ≤ D := by exact_mod_cast (good j).1
    linarith only [c])
  have q : x 3 ≤ 0.01 := mix_le hx 3 _ (fun j => by
    have c : 100*(s j 3 : ℝ) ≤ D := by exact_mod_cast (good j).2.1
    linarith only [c])
  have r : x 0 ≤ 0.719275 := mix_le hx 0 _ (fun j => by
    have c : 1000000*(s j 0 : ℝ) ≤ 719275*D := by exact_mod_cast (good j).2.2.2.1
    linarith only [c])
  have t : x 4 ≤ 0.719275 := mix_le hx 4 _ (fun j => by
    have c : 1000000*(s j 4 : ℝ) ≤ 719275*D := by exact_mod_cast (good j).2.2.2.2.1
    linarith only [c])
  have f := fun j => (good j).2.2.2.2.2
  have m : 0.699276 ≤ x a := by
    obtain ⟨w,hw,sw,vx⟩ := hx
    have le (j : J) : 0.699276 ≤ decode (s j) a := by
      have c : 699276*(D:ℝ) ≤ 1000000*s j a := by exact_mod_cast (good j).2.2.1
      apply (le_div_iff₀ den).mpr
      linarith only [c]
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (le j) (hw j))
    rwa [← Finset.sum_mul,sw,one_mul,← vx] at total
  change 0.99 ≤ 1-x 2 ∧ 0.99 ≤ 1-x 3 ∧ 0.280725 ≤ 1-x 0 ∧ 0.280725 ≤ 1-x 4 ∧
    (1-x 0 ≤ 0.300724 ∨ 1-x 1 ≤ 0.300724 ∨ 1-x 4 ≤ 0.300724) ∧
    1-x 1 ≤ 1-x 0+0.01 ∧ 1-x 4 ≤ 1-x 0+0.01 ∧ 1-x 0 ≤ 1-x 4+0.01 ∧
    1-x 1 ≤ 1-x 4+0.01
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_,?_,?_⟩
  · rcases ha with rfl|rfl|rfl
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  · linarith only [mix_diff hx 0 1 (fun j => (f j).1)]
  · linarith only [mix_diff hx 0 4 (fun j => (f j).2.1)]
  · linarith only [mix_diff hx 4 0 (fun j => (f j).2.2.1)]
  · linarith only [mix_diff hx 4 1 (fun j => (f j).2.2.2)]

theorem interpret {s : Cell} {x : Gap} (h : Valid s) (hx : InCell s x)
    (a : ℝ) (pa : 0 ≤ a) (ha : x 0 = 1-a^2 ∨ x 4 = 1-a^2) :
    Narrow (lengths x) ∨ Impossible (lengths x) ∨ StrongGain (lengths x) a ∨ Neighborhood (lengths x) := by
  induction h with
  | @finish s w h =>
    cases w with
    | thin u v => exact Or.inl (thin_cell hx h)
    | exclude p => exact Or.inr (Or.inl (exclude_cell hx h))
    | gain lo price m p q => exact Or.inr (Or.inr (Or.inl (gain_cell hx h a pa ha)))
    | localFit => exact Or.inr (Or.inr (Or.inr (patch_cell hx h)))
  | bisect i j ne eq _ _ hl hr =>
    exact (divide ne eq hx).elim hl hr
end
end Tetra.Far
