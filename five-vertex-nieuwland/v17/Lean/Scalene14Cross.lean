import Scalene14Slice
noncomputable section
namespace Five.Scalene14
open Tetra Real
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000

variable {X Z : Row} {h p u l : ℝ}

variable {r0 z : ℝ}
lemma tilt (g0 : Gate r0 z) (c : cross X Z h p u l)
    (hh : 0<h) (pp : 0≤p) (up : p≤h) (pu : 0<u) (ul : u≤l) (xp : 2*max p (h-p) ≤ z*h) (zl : 2*l ≤ z*(u+l)) :
    ∃ a b D, laws r0 X Z h (u+l) a b D := by
  rcases le_total (2*p) h with g|g
  · exact upright g0 c hh pp g pu.le ul (pu.trans_le ul)
      (by linarith only [xp,le_max_right p (h-p)]) zl
  let W : Row := fun i => h-X i
  have cw : cross W Z h (h-p) u l := by
    intro i
    unfold W
    rcases c i with ⟨k,m,e⟩|⟨k,m,e⟩
    · exact Or.inl ⟨sub_nonneg.mpr m,sub_le_self _ k,e⟩
    exact Or.inr ⟨by rw [k],m,e⟩
  obtain ⟨a,b,D,un,d,e,f,k,r⟩ := upright g0 cw hh (sub_nonneg.mpr up)
    (by linarith only [g]) pu.le ul (pu.trans_le ul)
    (by linarith only [xp,le_max_left p (h-p)]) zl
  have eq (i j) : high X Z (-a) b i - high X Z (-a) b j =
      high W Z a b i - high W Z a b j := by unfold high W;ring
  have low (i j) : wide X Z (-a) b i - wide X Z (-a) b j =
      wide W Z a b j - wide W Z a b i := by unfold wide W;ring
  exact ⟨-a,b,D,by rw [neg_sq,un],d,e,fun i j => (eq i j).trans_le (f i j),
    fun i j => (eq i j).trans_le (k i j),fun i j => (low i j).trans_le (r j i)⟩

theorem narrow (g0 : Gate r0 z) (c : cross X Z h p u l)
    (hh : 0<h) (pp : 0≤p) (up : p≤h) (pu : 0<u) (pl : 0<l)
    (xp : 2*max p (h-p) ≤ z*h) (zl : 2*max u l ≤ z*(u+l)) :
    ∃ a b D, laws r0 X Z h (u+l) a b D := by
  rcases le_total u l with g|g
  · exact tilt g0 c hh pp up pu g xp (by linarith only [zl,le_max_right u l])
  let W : Row := fun i => -Z i
  have cw : cross X W h p l u := by
    intro i
    unfold W
    rcases c i with ⟨k,m,e⟩|⟨k,m,e⟩
    · exact Or.inl ⟨k,m,by rw [e,neg_zero]⟩
    exact Or.inr ⟨k,neg_le_neg e,by linarith only [m]⟩
  obtain ⟨a,b,D,un,d,e,f,k,r⟩ := tilt g0 cw hh pp up pl g xp (by linarith only [zl,le_max_left u l])
  have eq (i j) : high X Z a (-b) i - high X Z a (-b) j =
      high X W a b i - high X W a b j := by unfold high W;ring
  have low (i j) : wide X Z a (-b) i - wide X Z a (-b) j =
      wide X W a b j - wide X W a b i := by unfold wide W;ring
  rw [add_comm u l]
  exact ⟨a,-b,D,by rw [neg_sq,un],d,e,fun i j => (eq i j).trans_le (f i j),
    fun i j => (eq i j).trans_le (k i j),fun i j => (low i j).trans_le (r j i)⟩


def cost (R h : ℝ) := R + h/R

lemma bridge {R a : ℝ} (Rp : 0<R) (pa : 0<a) (ha : h/R ≤ a) (ua : a ≤ R) :
    a+h/a ≤ cost R h := by
  unfold cost
  have e := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ua)
  have q : h/R*R=h := div_mul_cancel₀ _ Rp.ne'
  have t : h/a*a=h := div_mul_cancel₀ _ pa.ne'
  apply le_of_mul_le_mul_right _ pa
  linarith only [e,q,t]

lemma small_case {R t D : ℝ} (Rb : 0.7 ≤ R ∧ R ≤ 1) (hh : h≤0.22) (ph : 0<h) (pt : 0<t) (ht : t≤h/R)
    (pd : 0<D) (sq : D^2 ≤ h^2+t^2) :
    max D (max h t) + min R ((h*t/D)/(max h t)) ≤ cost R h := by
  have Rp : 0<R := by linarith only [Rb.1]
  let M := max h t
  have hm : h≤M := le_max_left _ _
  have tm : t≤M := le_max_right _ _
  have pm : 0<M := ph.trans_le hm
  have q : h ≤ h/R := (le_div_iff₀ Rp).mpr (mul_le_of_le_one_right ph.le (by linarith only [Rb.2]))
  have m : M ≤ h/R := max_le q ht
  rcases le_total D (h/R) with k|k
  · unfold cost
    rw [add_comm R]
    exact add_le_add (max_le k m) (min_le_left _ _)
  have g : D ≤ R := by
    have lo := Rb.1
    have z : t ≤ 0.32 := ht.trans ((div_le_iff₀ Rp).mpr (by linarith only [lo,hh]))
    apply le_of_sq_le_sq _ Rp.le
    linarith only [sq,pow_le_pow_left₀ ph.le hh 2,pow_le_pow_left₀ pt.le z 2,pow_le_pow_left₀ (by norm_num) Rb.1 2]
  have b : (h*t/D)/M ≤ h/D := by
    rw [div_le_iff₀ pm,←mul_div_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left tm ph.le) pd.le
  change max D M + min _ ((h*t/D)/M) ≤ _
  rw [max_eq_left (m.trans k)]
  exact le_trans (add_le_add (le_refl _) (le_trans (min_le_right _ _) b)) (bridge Rp pd k g)
#print axioms narrow
end Five.Scalene14
