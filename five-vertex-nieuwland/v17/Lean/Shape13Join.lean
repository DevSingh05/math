import Shape13Board
import Shape13Tail
/-! Independent heights over the complete positive quadrant. -/
noncomputable section
namespace Five.Shape13
open Tetra Tetra.Expansion FourVertex Box7 Board
set_option maxHeartbeats 6500000
set_option maxRecDepth 43000

lemma certified {h b : ℝ} (ph : 0<h) (k : Witness (body h b) 1.00722384) :
    Origin.scale < number (hull (body h b)) := by
  have f : Meter.Full (body h b) := Ana12.full (by norm_num) ph
  exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2] : Origin.scale < 1.00722384)
    (Five.lower f (by norm_num) k)

section
variable (z0 : covers ⟨1117730000000,1118000000000,0,10000000,true⟩)
variable (z1 : covers ⟨1118000000000,1120000000000,0,50000000,true⟩)
variable (z2 : covers ⟨1120000000000,1130000000000,0,200000000,true⟩)
variable (z3 : covers ⟨1130000000000,1170000000000,0,2000000000,true⟩)
variable (z4 : covers ⟨1170000000000,1250000000000,0,10000000000,true⟩)
variable (z5 : covers ⟨1250000000000,1260000000000,0,10000000000,true⟩)
variable (z6 : covers ⟨0,1500000000000,1260000000000,1500000000000,false⟩)
variable (z7 : covers ⟨0,2000000000000,1500000000000,2000000000000,false⟩)
variable (z8 : covers ⟨0,3000000000000,2000000000000,3000000000000,false⟩)
variable (z9 : covers ⟨0,4000000000000,3000000000000,4000000000000,false⟩)
variable (z10 : covers ⟨0,6000000000000,4000000000000,6000000000000,false⟩)
variable (z11 : covers ⟨0,9000000000000,6000000000000,9000000000000,false⟩)
variable (z12 : covers ⟨0,15000000000000,9000000000000,15000000000000,false⟩)
include z0 z1 z2 z3 z4 z5 in
theorem small_band {h b : ℝ} (ph : 1.11773 ≤ h) (ord : h ≤ b) (hi : b ≤ 1.26) :
    Origin.scale < number (hull (body h b)) := by
  have p : 0 < h := by linarith
  rcases le_or_gt h 1.118 with t0|t0
  · rcases le_or_gt (b-h) 0.00001 with d|d
    · apply certified p
      have u := z0 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
      simpa [taller] using u
    exact (paid fifth_ok (h:=h) (by norm_num [fifth];linarith)
      (by norm_num [fifth];linarith) (by norm_num [fifth];linarith) hi).2
  rcases le_or_gt h 1.12 with t1|t1
  · rcases le_or_gt (b-h) 0.00005 with d|d
    · apply certified p
      have u := z1 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
      simpa [taller] using u
    exact (paid fourth_ok (h:=h) (by norm_num [fourth];linarith)
      (by norm_num [fourth];linarith) (by norm_num [fourth];linarith) hi).2
  rcases le_or_gt h 1.13 with t2|t2
  · rcases le_or_gt (b-h) 0.0002 with d|d
    · apply certified p
      have u := z2 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
      simpa [taller] using u
    exact (paid third_ok (h:=h) (by norm_num [third];linarith)
      (by norm_num [third];linarith) (by norm_num [third];linarith) hi).2
  rcases le_or_gt h 1.17 with t3|t3
  · rcases le_or_gt (b-h) 0.002 with d|d
    · apply certified p
      have u := z3 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
      simpa [taller] using u
    exact (paid second_ok (h:=h) (by norm_num [second];linarith)
      (by norm_num [second];linarith) (by norm_num [second];linarith) hi).2
  rcases le_or_gt h 1.25 with t4|t4
  · rcases le_or_gt (b-h) 0.01 with d|d
    · apply certified p
      have u := z4 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
      simpa [taller] using u
    exact (paid first_ok (h:=h) (by norm_num [first];linarith)
      (by norm_num [first];linarith) (by norm_num [first];linarith) hi).2
  apply certified p
  have u := z5 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith) (.inr rfl)
  simpa [taller] using u
include z6 z7 z8 z9 z10 z11 z12 in
theorem upper_band {h b : ℝ} (ph : 0<h) (ord : h ≤ b) (lo : 1.26 ≤ b) :
    Origin.scale < number (hull (body h b)) := by
  rcases le_or_gt b 1.5 with t6|t6
  · exact certified ph (z6 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 2 with t7|t7
  · exact certified ph (z7 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 3 with t8|t8
  · exact certified ph (z8 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 4 with t9|t9
  · exact certified ph (z9 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 6 with t10|t10
  · exact certified ph (z10 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 9 with t11|t11
  · exact certified ph (z11 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  rcases le_or_gt b 15 with t12|t12
  · exact certified ph (z12 h b (by norm_num [inside];constructor <;> constructor <;> linarith) (.inl ord))
  apply lt_of_lt_of_le _ (Five.lower (Ana12.full (x:=0) (y:=0) (u:=0) (v:=0) (e:=1) (b:=b)
    (by norm_num) ph) (by norm_num : (0:ℝ)<1.008) (far t12.le))
  linarith only [Origin.scale_interval.2]
end
#print axioms small_band
#print axioms upper_band
end Five.Shape13
