import Tri16Cone
/-! Sufficient slope cones for the pole view, covering the entire range
of positive total heights and all divisions between the two poles. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Real Oblique14 Chord15
set_option maxRecDepth 28000
set_option maxHeartbeats 5900000
variable {a h x y u p q v r t c b : ℝ}

def loss (r t : ℝ) := |r*t|/(M t*Dn r t)

lemma economy (r t : ℝ) :
    W r t ^2+loss r t ^2≤1 ∧ K t ^2+loss r t ^2≤1 := by
  have d := dp r t
  have m := mp t
  have f : Dn r t ^2=1+t^2+r^2 := sq_sqrt (by positivity)
  have g := me t
  unfold W K loss
  rw [div_pow,div_pow,div_pow,sq_abs,mul_pow,mul_pow]
  constructor <;> field_simp <;> rw [f] <;>
    simp only [show M t^4=(M t^2)^2 by ring,g] <;> nlinarith only [sq_nonneg r,sq_nonneg t]

lemma rate (m w : ℝ) (_pc : 0<c) (pb : 0<b) (eq : c^2+b^2=1)
    (ph : 0<h) (cap : h*c≤b) (top : c+h*b≤0.992)
    (cost : m^2+w^2≤1) (l : m≤c) : m+h*w ≤ 0.992 := by
  have dot : c*m+b*w ≤ 1 := by linarith only [eq,cost,sq_nonneg (c-m),sq_nonneg (b-w)]
  apply le_trans _ top
  apply le_of_mul_le_mul_left _ pb
  linarith only [mul_le_mul_of_nonneg_left dot ph.le,
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr cap),congrArg (fun z => h*z) eq]

lemma small (pc : 0<c) (pb : 0<b) (eq : c^2+b^2=1)
    (rt : b ≤ c*|t|) (rr : b*M t ≤ c*|r|) :
    W r t ≤ c ∧ K t ≤ c := by
  have d := dp r t
  have m := mp t
  have f : Dn r t ^2=M t^2+r^2 := by rw [me];exact sq_sqrt (by positivity)
  have z := pow_le_pow_left₀ (mul_pos pb m).le rr 2
  rw [mul_pow,mul_pow,sq_abs] at z
  have y := pow_le_pow_left₀ pb.le rt 2
  rw [mul_pow,sq_abs] at y
  unfold W K
  rw [div_le_iff₀ d,div_le_iff₀ m]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,f];linarith only [z,congrArg (fun x => x*M t^2) eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,me];linarith only [y,eq]

def cone (h r t : ℝ) : Prop :=
  ∃ c b : ℝ, 0<c ∧ 0<b ∧ c^2+b^2=1 ∧ h*c≤b ∧ c+h*b≤0.992 ∧
    b ≤ c*|t| ∧ b*M t ≤ c*|r|

theorem band (m : Cross a h x y u p q v) (g : slopes x y u p q v r t)
    (ok : cone h r t) : 1.008 ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨c,b,pc,pb,e,z,j,l,o⟩ := ok
  obtain ⟨w,k⟩ := small pc pb e l o
  have e1 := rate _ _ pc pb e m.ph z j (economy r t).1 w
  have e2 := rate _ _ pc pb e m.ph z j (economy r t).2 k
  have pe : 0≤h*loss r t :=
    mul_nonneg m.ph.le (div_nonneg (abs_nonneg _) (mul_pos (mp t) (dp r t)).le)
  have eq : |h*r*t/(M t*Dn r t)|=h*loss r t := by
    rw [mul_assoc h r t,abs_div,abs_mul,abs_of_pos m.ph,abs_of_pos (mul_pos (mp t) (dp r t)),loss,mul_div_assoc]
  have ex := abs_le.mp eq.le
  have e3 : a*W r t+(1-a)*K t+h*loss r t≤0.992 := by
    linarith only [mul_le_mul_of_nonneg_left e1 m.pos.1,mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr m.pos.2)]
  have e4 : (1-a)*W r t+a*K t+h*loss r t≤0.992 := by
    linarith only [mul_le_mul_of_nonneg_left e2 m.pos.1,mul_le_mul_of_nonneg_left e1 (sub_nonneg.mpr m.pos.2)]
  apply align m g (by norm_num)
  unfold feeOK B
  split_ands <;> linarith only [e1,e2,e3,e4,ex.1,ex.2,pe]

theorem ranges (ph : h≤0.8661)
    (g : (h≤0.114 ∧ 7≤24*|t| ∧ 7*M t≤24*|r|) ∨
         (h≤0.32 ∧ 3≤4*|t| ∧ 3*M t≤4*|r|) ∨
         (h≤0.49 ∧ 4≤3*|t| ∧ 4*M t≤3*|r|) ∨
         (h≤0.74 ∧ 24≤7*|t| ∧ 24*M t≤7*|r|) ∨
         (112≤15*|t| ∧ 112*M t≤15*|r|)) : cone h r t := by
  rcases g with ⟨k,p,q⟩|⟨k,p,q⟩|⟨k,p,q⟩|⟨k,p,q⟩|⟨p,q⟩
  · refine ⟨24/25,7/25,?_⟩;split_ands <;> norm_num <;> linarith
  · refine ⟨4/5,3/5,?_⟩;split_ands <;> norm_num <;> linarith
  · refine ⟨3/5,4/5,?_⟩;split_ands <;> norm_num <;> linarith
  · refine ⟨7/25,24/25,?_⟩;split_ands <;> norm_num <;> linarith
  refine ⟨15/113,112/113,?_⟩;split_ands <;> norm_num <;> linarith
#print axioms band
#print axioms ranges
end Five.Tri16
