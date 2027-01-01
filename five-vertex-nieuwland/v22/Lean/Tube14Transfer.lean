import Tube14Ball
import Tube14Center
import Tube14Flat
import Tube14Rates
/-! Homothetic transfer of a verified centered placement to a solid
whose vertices move independently, including out of the equator. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Box7 Metric
open Shape13 (body)
set_option maxHeartbeats 5700000
set_option maxRecDepth 42000

variable {h b : ℝ} {Q : Solid}
lemma transfer {z : Space} {r t k : ℝ} (rp : 0<r)
    (sub : closedBall z r ⊆ hull (body h b)) (base : certifiedRate h b k)
    (pt : 0<t) (lt : t<1) (cost : 1.00722382535*(1+t)/(1-t) < k)
    (u : dist Q (body h b) < t*r) : Origin.scale < number (hull Q) := by
  have full := Radial.full rp sub
  obtain ⟨a,d⟩ := Bracket.persist pt lt (ball_subset_closedBall.trans sub) u
  have fq := Bracket.inflate (sub_pos.mpr lt) full a
  have v := Bracket.nested full (by linarith) (by linarith) a d
    (by norm_num : (0:ℝ)<1.00722382535) (cost.trans_le base)
  exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (le_csSup (bdd fq) v)

theorem long_bound (ph : 0<h) (o : h ≤ b) (t : 3 ≤ b)
    (m : dist Q (body h b) ≤ 0.00014) : Origin.scale < number (hull Q) := by
  obtain ⟨z,c⟩ := wide ph (ph.trans_le o) (by norm_num : (0:ℝ)<0.375) (by linarith)
  exact transfer (by norm_num) c (tall ph o t) (by norm_num : (0:ℝ)<0.00038)
    (by norm_num) (by norm_num) (by linarith)

theorem upper_bound (ph : 0<h) (o : h ≤ b) (t : 1.5 ≤ b)
    (m : dist Q (body h b) ≤ 0.00004) : Origin.scale < number (hull Q) := by
  obtain ⟨z,c⟩ := wide ph (ph.trans_le o) (by norm_num : (0:ℝ)<0.30) (by linarith)
  exact transfer (by norm_num) c (high ph o t) (by norm_num : (0:ℝ)<0.000135)
    (by norm_num) (by norm_num) (by linarith)

theorem away (ph : 0<h) (o : h ≤ b) (t : 1.26 ≤ b)
    (m : dist Q (body h b) ≤ 0.0000125) : Origin.scale < number (hull Q) := by
  obtain ⟨z,c⟩ := wide ph (ph.trans_le o) (by norm_num : (0:ℝ)<0.27) (by linarith)
  exact transfer (by norm_num) c (upper ph o t) (by norm_num : (0:ℝ)<0.000047)
    (by norm_num) (by norm_num) (by linarith)

theorem above (lo : 1.13 ≤ h) (o : h ≤ b)
    (m : dist Q (body h b) ≤ 0.0000165) : Origin.scale < number (hull Q) :=
  transfer (by norm_num) (main_ball (by linarith) o) (moderate lo o)
    (by norm_num : (0:ℝ)<0.000037) (by norm_num) (by norm_num) (by linarith)

theorem rising (lo : 1.11773 ≤ h) (o : h ≤ b)
    (m : dist Q (body h b) ≤ 0.00000019) : Origin.scale < number (hull Q) :=
  transfer (by norm_num) (main_ball (by linarith) o) (middle lo o)
    (by norm_num : (0:ℝ)<0.00000043) (by norm_num) (by norm_num) (by linarith)

theorem small_cell (ph : 0<h) (o : h ≤ b) (t : h+b ≤ 0.17)
    (f : Meter.Full Q) (m : dist Q (body h b) ≤ 0.00001) :
    Origin.scale < number (hull Q) := by
  have k := Five.lower f (by norm_num) (flat ph (ph.trans_le o) t m)
  linarith only [k,Origin.scale_interval.2]

theorem lower_bound (ph : 0<h) (o : h ≤ b) (t : h ≤ 1.095) (f : Meter.Full Q)
    (m : dist Q (body h b) ≤ 0.000000076) : Origin.scale < number (hull Q) := by
  rcases le_total (h+b) 0.17 with k|k
  · exact small_cell ph o k f (by linarith)
  obtain ⟨_,c⟩ := wide ph (ph.trans_le o) (by norm_num : (0:ℝ)<0.072) (by linarith)
  exact transfer (by norm_num) c (short ph o t) (by norm_num : (0:ℝ)<0.00000107)
    (by norm_num) (by norm_num) (by linarith)

theorem outside (ph : 0<h) (o : h ≤ b) (f : Meter.Full Q) (nc : ¬critical h b)
    (m : dist Q (body h b) ≤ 0.000000076) : Origin.scale < number (hull Q) := by
  rcases le_total h 1.095 with l|l
  · exact lower_bound ph o l f m
  exact transfer (by norm_num) (main_ball l o) (other l o nc)
    (by norm_num : (0:ℝ)<0.00000017) (by norm_num) (by norm_num) (by linarith)

theorem sorted (ph : 0<h) (o : h ≤ b) (f : Meter.Full Q)
    (m : dist Q (body h b) ≤ 0.000000076) : rigid Q := by
  by_cases k : critical h b
  · exact central k.1 k.2.1 o k.2.2 (by linarith)
  exact Shape13.trivial_rigid (outside ph o f k m)
#print axioms sorted
#print axioms outside
#print axioms long_bound
#print axioms upper_bound
#print axioms away
#print axioms above
#print axioms rising
#print axioms small_cell
end Five.Tube14
