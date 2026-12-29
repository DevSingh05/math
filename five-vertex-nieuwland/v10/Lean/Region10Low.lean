import Region10Wide
noncomputable section
namespace Five.Strip10.Data
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
variable (d : Data)

lemma place_low (plate : Plate d) {c e : Space} (g : Ortho2 c e)
    (w : ∀ i, |⟪c,d.P i⟫| ≤ 5*d.b) (v : ∀ i, |⟪e,d.P i⟫| ≤ 252/277*d.b) :
    Witness d.P s := by
  refine ⟨axis,side,c,e,(1/2,0),?_,g,?_⟩
  · simp only [Ortho2,axis,side,Five.triple];norm_num
  intro i
  change (s*⟪c,d.P i⟫+1/2,s*⟪e,d.P i⟫+0) ∈ _
  apply plate
  · unfold s;linarith only [abs_le.mp (w i),d.thin]
  · unfold s;linarith only [abs_le.mp (w i),d.thin]
  · unfold s;rw [abs_le];constructor <;> linarith only [abs_le.mp (v i),d.pb]

theorem outside (plate : Plate d) (lo : d.H ≤ 2.18*d.b) (off : d.b ≤ |d.y|) : Witness d.P s := by
  have sy : d.H*50/109 ≤ |d.y| := by linarith only [lo,off]
  have sg : (d.H*50/109)^2 ≤ d.y^2 := by
    rw [←sq_abs d.y]
    exact pow_le_pow_left₀ (by linarith only [d.pos]) sy _
  have norm : |d.v| ≤ 252/277 := by
    rw [v,abs_div,abs_of_pos d.pos,div_le_iff₀ d.pos]
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) d.pos.le)
    rw [sq_abs]
    linarith only [sg,d.sq,sq_nonneg d.H]
  apply d.place_low plate d.plug
  · intro i
    by_cases h : i=4
    · rw [h,d.forward,abs_of_pos d.pos];linarith only [lo,d.pb]
    exact (d.horizontal h).1.trans (by linarith only [d.pb])
  · intro i
    by_cases h : i=4
    · rw [h,d.normal,abs_zero];linarith only [d.pb]
    obtain ⟨_,b,e⟩ := d.foot i h
    simp [C,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,e,abs_mul]
    exact (mul_le_mul b norm (abs_nonneg _) d.pb.le).trans_eq (mul_comm _ _)

theorem inside (plate : Plate d) (lo : d.H ≤ 2.18*d.b) (off : |d.y| ≤ d.b) : Witness d.P s := by
  have height : d.z ≤ 2.18*d.b :=
    (le_of_sq_le_sq (by linarith only [d.sq,sq_nonneg d.y] : d.z^2 ≤ d.H^2) d.pos.le).trans lo
  let t : ℝ := if 0 ≤ d.y then 1 else -1
  let c := A (115/277) (252/277*t)
  let e := A (252/277) (-115/277*t)
  have g : Ortho2 c e := by
    simp only [Ortho2,c,e,A,Five.triple]
    unfold t;split_ifs <;> norm_num
  apply d.place_low plate g
  · intro i
    by_cases h : i=4
    · rw [h,d.tip]
      simp only [c,A,Five.triple]
      rw [abs_le];unfold t;split_ifs <;> constructor <;> linarith [abs_le.mp off,d.high]
    obtain ⟨_,b,w⟩ := d.foot i h
    simp [c,A,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,w]
    norm_num
    linarith only [b,d.pb]
  · intro i
    by_cases h : i=4
    · rw [h,d.tip]
      simp only [e,A,Five.triple]
      rw [abs_le];unfold t;split_ifs <;> constructor <;> linarith [abs_le.mp off,d.high]
    obtain ⟨_,b,w⟩ := d.foot i h
    simp [e,A,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,w]
    norm_num
    linarith only [b,d.pb]

theorem low (a : Plate d) (lo : d.H ≤ 2.18*d.b) : Witness d.P s := by
  rcases le_total d.b |d.y| with l|l
  · exact d.outside a lo l
  exact d.inside a lo l

theorem complete (a : Plate d) : Witness d.P s := by
  rcases le_total d.H (2.18*d.b) with l|l
  · exact d.low a l
  exact d.away l

#print axioms low
#print axioms complete
end Five.Strip10.Data
