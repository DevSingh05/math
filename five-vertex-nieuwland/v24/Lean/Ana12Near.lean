import Ana12Stable

/-! A possible minimizer near the equator has to keep both poles close
to its axis. The two departures are constrained independently. -/
noncomputable section
namespace Five.Ana12
open Tetra FourVertex
set_option maxHeartbeats 4000000
set_option maxRecDepth 31000

variable {e x y h u v b r t w : ℝ} {Q : Solid}

theorem necessary (sgn : e^2=1) (pos : 0 < w) (small : w ≤ 1/4)
    (ph : 4*w ≤ h ∧ h ≤ 1.2) (pb : 4*w ≤ b ∧ b ≤ 1.2)
    (dr : 0≤r ∧ r≤0.18) (rad : x^2+y^2=r^2)
    (dt : 0≤t ∧ t≤0.18) (off : u^2+v^2=t^2)
    (near : dist Q (model e x y h u v b) ≤ w/1000000)
    (bad : number (hull Q) ≤ Origin.scale) :
    1.0595*(1+r)<h ∧ 1.0595*(1+t)<b := by
  constructor
  · by_contra! k
    have l := stable sgn pos small ph.1 pb.1 dr.1 (by linarith only [dr]) rad dt.1
      (by linarith only [dt]) off.le k (by linarith only [dt,pb])
      (by linarith only [dt,pb]) near
    linarith only [l.2.1,bad,Origin.scale_interval.2]
  by_contra! k
  let g : Equiv.Perm Vertex := Equiv.swap 3 4
  have eq : model (-e) u v b x y h = (model e x y h u v b) ∘ g := by
    funext i
    fin_cases i <;> norm_num [model,g,Equiv.swap_apply_def]
  have cl : dist (Q ∘ g) (model (-e) u v b x y h) ≤ w/1000000 := by
    rw [eq,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have d := (dist_le_pi_dist Q (model e x y h u v b) (g i)).trans near
    rwa [dist_eq_norm] at d
  have l := (stable (by rw [neg_sq,sgn]) pos small pb.1 ph.1 dt.1
      (by linarith only [dt]) off dr.1 (by linarith only [dr]) rad.le k
      (by linarith only [dr,ph]) (by linarith only [dr,ph]) cl).2.1
  rw [Meter.reindex] at l
  linarith only [l,bad,Origin.scale_interval.2]

theorem central (sgn : e^2=1) (ph : 1 ≤ h ∧ h ≤ 1.1177) (pb : 1 ≤ b ∧ b ≤ 1.1177)
    (rad : x^2+y^2≤0.18^2) (off : u^2+v^2≤0.18^2)
    (near : dist Q (model e x y h u v b) ≤ 0.00000025)
    (bad : number (hull Q) ≤ Origin.scale) :
    x^2+y^2<0.055^2 ∧ u^2+v^2<0.055^2 := by
  let r := Real.sqrt (x^2+y^2)
  let t := Real.sqrt (u^2+v^2)
  have d : x^2+y^2=r^2 := (Real.sq_sqrt (by positivity)).symm
  have f : u^2+v^2=t^2 := (Real.sq_sqrt (by positivity)).symm
  have g : 0≤r ∧ r≤0.18 :=
    ⟨Real.sqrt_nonneg _,le_of_sq_le_sq (by rw [←d];exact rad) (by norm_num)⟩
  have j : 0≤t ∧ t≤0.18 :=
    ⟨Real.sqrt_nonneg _,le_of_sq_le_sq (by rw [←f];exact off) (by norm_num)⟩
  obtain ⟨l,h1⟩ := necessary (h:=h) (b:=b) (Q:=Q) sgn (by norm_num : (0:ℝ)<1/4) (by norm_num)
    (by constructor <;> linarith only [ph]) (by constructor <;> linarith only [pb])
    g d j f (by linarith only [near]) bad
  rw [d,f]
  exact ⟨pow_lt_pow_left₀ (by linarith only [ph,l]) g.1 (by decide),
    pow_lt_pow_left₀ (by linarith only [pb,h1]) j.1 (by decide)⟩
#print axioms necessary
#print axioms central
end Five.Ana12
