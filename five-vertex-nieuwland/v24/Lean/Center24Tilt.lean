import Center24Gap
/-! A successful host must use a genuinely separated pole.
The scale and orientation are independent of the moving view. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Oblique14 Tetra.Expansion
open Center23 (unit normal gap)
open Passage17 (dev)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000
variable {P : Solid} {A B C D n : Space} {s : ℝ} {t : Plane} {I : Finset Vertex}
variable {a h x y u p q v : ℝ}

lemma behind {a b c p : ℝ} (la : a≤p) (lb : b≤p) (lc : c≤p) :
    Q a b c ≤ (3*p-(a+b+c))^2 := by
  unfold Q
  linarith only [mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lb),
    mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lc),
    mul_nonneg (sub_nonneg.mpr lb) (sub_nonneg.mpr lc)]

lemma exposure (m : Near a h x y u p q v) (nn : ⟪n,n⟫=1)
    (k : Vertex) (pole : k=3 ∨ k=4)
    (high : ∀ j ∈ ({0,1,2}:Finset Vertex),
      ⟪n,family a h x y u p q v j⟫≤⟪n,family a h x y u p q v k⟫) :
    0.4075 < |n 2| := by
  let f := fun i => ⟪n,family a h x y u p q v i⟫
  have j : f 0≤f k := high 0 (by decide)
  have l : f 1≤f k := high 1 (by decide)
  have d : f 2≤f k := high 2 (by decide)
  by_contra! small
  have low : 0.7498*(1-n 2*n 2)≤Q (f 0) (f 1) (f 2) := by
    simpa only [f,dir,add_zero] using (energy m nn 0).1
  have e := projections m nn 0
  simp only [dir,add_zero] at e
  have z := m.poles
  simp only [dev,Trial16.deviation,max_le_iff,abs_le] at z
  have step {r : ℝ} (bound : |r|≤0.6454) : |3*r*n 2|≤0.7891 := by
    rw [mul_assoc,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul bound small (abs_nonneg _) (by norm_num)]
  have hi : 3*f k-(f 0+f 1+f 2) ≤ 0.7901 := by
    unfold f
    rcases pole with rfl|rfl
    · have b := step (r:=u) (by rw [abs_le];constructor <;>linarith only [z])
      linarith only [abs_le.mp b,abs_le.mp e.1]
    have b := step (r:=v) (by rw [abs_le];constructor <;>linarith only [z])
    linarith only [abs_le.mp b,abs_le.mp e.2]
  have v1 := pow_le_pow_left₀ (by linarith only [j,l,d]) hi 2
  have v2 := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs] at v2
  linarith only [v1,v2,low,behind j l d]

lemma polar (m : Near a h x y u p q v) (nn : ⟪n,n⟫=1) (hi : 0.4075 < |n 2|) :
    let P := family a h x y u p q v
    0.525 < |⟪n,P 4-P 3⟫| := by
  intro P
  rw [Shadow9.dot] at nn
  obtain ⟨one,two,_⟩ := Center23.unit_bound nn
  have z := m.poles
  simp only [dev,Trial16.deviation,max_le_iff,abs_le] at z
  have X : |p-x|≤0.00023 := by rw [abs_le];constructor <;>linarith only [z]
  have Y : |q-y|≤0.00023 := by rw [abs_le];constructor <;>linarith only [z]
  have hp : 1.29≤u+v := by linarith only [z]
  have D := mul_le_mul hp hi.le (by norm_num) (by linarith only [hp])
  by_contra! bad
  rw [abs_le,inner_sub_right] at bad
  norm_num [P,family,Shadow9.dot] at bad
  rcases le_total 0 (n 2) with h|h
  · rw [abs_of_nonneg h] at D
    linarith only [D,bad,abs_le.mp (Center23.small_product X one),abs_le.mp (Center23.small_product Y two)]
  rw [abs_of_nonpos h] at D
  linarith only [D,bad,abs_le.mp (Center23.small_product X one),abs_le.mp (Center23.small_product Y two)]

lemma squared (P A B : Space) {z : Plane} (u : unit z) :
    ⟪z.1 • A+z.2 • B,P⟫^2 ≤ Add18.sq A B P := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,Add18.sq]
  unfold Center23.unit at u
  linarith only [congrArg (fun x => x*(⟪A,P⟫^2+⟪B,P⟫^2)) u,
    sq_nonneg (z.2*⟪A,P⟫-z.1*⟪B,P⟫)]

theorem host (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (fit : Triple22.fit (panel (family a h x y u p q v) A B)
      (shot C D ∘ family a h x y u p q v) s) :
    let P := family a h x y u p q v
    0.525^2 < Add18.sq A B (P 4-P 3) ∧ 0.4075^2 < Add18.sq A B Add18.vertical := by
  intro P
  obtain ⟨z,l,k,higher⟩ := loss m large ab cd (I:={0,1,2}) (by decide) (by decide) fit
  let n := z.1 • A+z.2 • B
  have nn : ⟪n,n⟫=1 := normal ab l
  have hi (i) (j : i∈({0,1,2}:Finset Vertex)) : ⟪n,P i⟫<⟪n,P k⟫ := by
    have h := higher i j
    rw [Center23.linear,Center23.linear] at h
    unfold n P
    linarith only [large,h]
  have pk : k=3 ∨ k=4 := by
    by_contra! bad
    exact (lt_irrefl _) (hi k (by fin_cases k <;> first | decide | simp_all))
  have gt := exposure m nn k pk (fun i j => (hi i j).le)
  have q := polar m nn gt
  have y := pow_lt_pow_left₀ q (by norm_num) (by decide : (2:ℕ)≠0)
  have x := pow_lt_pow_left₀ gt (by norm_num) (by decide : (2:ℕ)≠0)
  rw [sq_abs] at y x
  have val : ⟪n,Add18.vertical⟫=n 2 := by simp [Add18.vertical,Shadow9.dot]
  rw [←val] at x
  exact ⟨y.trans_le (squared _ _ _ l),x.trans_le (squared _ _ _ l)⟩
#print axioms host
end Five.Center24
