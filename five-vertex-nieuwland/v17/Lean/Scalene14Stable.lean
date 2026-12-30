import Scalene14
/-! Independent perturbations of all five points. A change of opposite
weights on the two poles moves the vertical coordinate alone. -/
noncomputable section
namespace Five.Scalene14
open Tetra FourVertex Real Metric
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {a h x y u l r z w : ℝ}
def center (a h x y u l : ℝ) : Space :=
  !₂[(1+a+x)/4,(h+y)/4,(l-u)/8]

lemma ball (v : Valid a h x y u l)
    (m : 8*w ≤ min 1 (min h (u+l))) :
    closedBall (center a h x y u l) w ⊆ hull (body a h x y u l) := by
  intro s hs
  let c := center a h x y u l
  have b (i : Fin 3) : |s i-c i| ≤ w := by
    have g := (s-c).norm_apply_le i
    rw [Real.norm_eq_abs] at g
    rw [mem_closedBall,dist_eq_norm] at hs
    exact g.trans hs
  have e := abs_le.mp (b 0)
  have f := v.ph
  have t := add_pos v.pu v.pl
  obtain ⟨m1,m2⟩ := le_min_iff.mp m
  obtain ⟨mh,mt⟩ := le_min_iff.mp m2
  let j := (s 1-c 1)/h
  let k := (s 2-c 2)/(u+l)
  have ej : j*h=s 1-c 1 := div_mul_cancel₀ _ f.ne'
  have ek : k*(u+l)=s 2-c 2 := div_mul_cancel₀ _ t.ne'
  have sj : |j| ≤ 1/8 := by
    rw [show j=(s 1-c 1)/h from rfl,abs_div,abs_of_pos f,div_le_iff₀ f]
    linarith only [b 1,mh]
  have sk : |k| ≤ 1/8 := by
    rw [show k=(s 2-c 2)/(u+l) from rfl,abs_div,abs_of_pos t,div_le_iff₀ t]
    linarith only [b 2,mt]
  have p : |a*j| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg v.ra.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) v.ra.2).trans sj
  have q : |(1-a)*j| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr v.ra.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ v.ra.1)).trans sj
  let α : Vertex → ℝ := ![1/4-(s 0-c 0)-(1-a)*j,1/4+(s 0-c 0)-a*j,1/4+j,1/8-k,1/8+k]
  have U : ∑ i, α i=1 := by simp [α,Fin.sum_univ_five];ring
  have nn : ∀ i ∈ Finset.univ, 0 ≤ α i := by
    intro i _
    fin_cases i <;> norm_num [α] <;>
      linarith only [e,m1,abs_le.mp sj,abs_le.mp sk,abs_le.mp p,abs_le.mp q]
  have id : ∑ i, α i • body a h x y u l i = s := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_five,α,body]
    · simp [c,center];ring
    · change j*h=s 1-((h+y)/4) at ej
      linarith only [ej]
    · change k*(u+l)=s 2-((l-u)/8) at ek
      linarith only [ek]
  rw [←id]
  exact (convex_convexHull ℝ _).sum_mem nn U fun i _ => subset_convexHull _ _ (Set.mem_range_self i)

theorem stable {t m : ℝ} {Q : Solid}
    (v : Valid a h x y u l) (kw : 8*w ≤ min 1 (min h (u+l)))
    (pt : 0<t) (ut : t<1) (pm : 0<m)
    (room : m*(1+t) < number (hull (body a h x y u l))*(1-t))
    (near : dist Q (body a h x y u l) < t*w) :
    Meter.Full Q ∧ m ≤ number (hull Q) ∧ passes (hull Q) m := by
  have f : Meter.Full (body a h x y u l) := full v.ph v.pu
  have k := ball v kw
  obtain ⟨g,j⟩ := Bracket.persist pt ut (ball_subset_closedBall.trans k) near
  have fq := Bracket.inflate (sub_pos.mpr ut) f g
  have pass := Bracket.nested f (sub_pos.mpr ut) (by positivity) g j pm ((div_lt_iff₀ (sub_pos.mpr ut)).mpr room)
  exact ⟨fq,le_csSup (bdd fq) pass,pass⟩

theorem tube {Q : Solid} (v : Valid a h x y u l) (sm : h≤0.088)
    (near : dist Q (body a h x y u l) ≤ 0.0000007*min h (u+l)) :
    Meter.Full Q ∧ 1.007224 ≤ number (hull Q) ∧ passes (hull Q) Origin.scale := by
  let w := min h (u+l)/8
  have ph := v.ph
  have m : 0<min h (u+l) := lt_min ph (add_pos v.pu v.pl)
  have kw : 8*w ≤ min 1 (min h (u+l)) := by
    unfold w;apply le_min <;> linarith only [min_le_left h (u+l),sm]
  have q : 1.007237 ≤ number (hull (body a h x y u l)) := by
    apply le_trans _ (all_heights v)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [sm,Rb.1]
  have gt : dist Q (body a h x y u l) < 0.000006*w := by
    unfold w;linarith only [near,m]
  obtain ⟨f,k,_⟩ := stable (m:=1.007224) (t:=0.000006) v kw (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [q]) gt
  exact ⟨f,k,Uniform.passes_below f (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩

theorem balanced_tube {Q : Solid} (v : Valid a h x y u l) (sm : h≤0.15)
    (px : 1/3≤x ∧ x≤2/3) (py : h/3≤y ∧ y≤2*h/3)
    (heights : u≤2*l ∧ l≤2*u)
    (near : dist Q (body a h x y u l) ≤ 0.0003*min h (u+l)) :
    Meter.Full Q ∧ 1.0073 ≤ number (hull Q) ∧ passes (hull Q) Origin.scale := by
  let w := min h (u+l)/8
  have ph := v.ph
  have m : 0<min h (u+l) := lt_min ph (add_pos v.pu v.pl)
  have kw : 8*w ≤ min 1 (min h (u+l)) := by
    unfold w;apply le_min <;> linarith only [min_le_left h (u+l),sm]
  have g : Gate 0.8 (4/3) := by constructor <;> norm_num
  have h0 := ratio g v
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [px])
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [py])
    (by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),max_le_iff];constructor <;> linarith only [heights])
  have q : 1.01265 ≤ number (hull (body a h x y u l)) := by
    apply le_trans _ h0
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [sm]
  have gt : dist Q (body a h x y u l) < 0.0025*w := by
    unfold w;linarith only [near,m]
  obtain ⟨f,k,_⟩ := stable (m:=1.0073) (t:=0.0025) v kw (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [q]) gt
  exact ⟨f,k,Uniform.passes_below f (by linarith only [Origin.scale_interval.1])
    (by linarith only [k,Origin.scale_interval.2])⟩

#print axioms ball
#print axioms stable
#print axioms tube
#print axioms balanced_tube
end Five.Scalene14
