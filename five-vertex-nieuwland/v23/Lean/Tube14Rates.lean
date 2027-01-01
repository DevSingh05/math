import Tube14Profile
/-! Certified lower envelopes. At the critical cell we instead use
a direct comparison with the proposed minimizer. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Box7 Real
open Shape13 (body Spec valid paid)
set_option maxHeartbeats 7800000
set_option maxRecDepth 38000
variable {h b : ℝ}

theorem tall (hp : 0<h) (o : h ≤ b) (t : 3 ≤ b) :
    certifiedRate h b 1.008 := by
  rcases le_or_gt b 4 with f|f
  · exact reduce (paid9 hp o (by linarith) (by linarith) t f) (by norm_num)
  rcases le_or_gt b 6 with g|g
  · exact reduce (paid10 hp o (by linarith) (by linarith) f.le g) (by norm_num)
  rcases le_or_gt b 9 with j|j
  · exact reduce (paid11 hp o (by linarith) (by linarith) g.le j) (by norm_num)
  rcases le_or_gt b 15 with k|k
  · exact reduce (paid12 hp o (by linarith) (by linarith) j.le k) (by norm_num)
  exact from_view hp (by norm_num) (Shape13.far k.le)

theorem high (hp : 0<h) (o : h ≤ b) (t : 1.5 ≤ b) :
    certifiedRate h b 1.0075 := by
  rcases le_or_gt b 2 with f|f
  · exact paid7 hp o (by linarith) (by linarith) t f
  rcases le_or_gt b 3 with g|g
  · exact paid8 hp o (by linarith) (by linarith) f.le g
  exact reduce (tall hp o g.le) (by norm_num)

theorem upper (hp : 0<h) (o : h ≤ b) (t : 1.26 ≤ b) :
    certifiedRate h b 1.00732 := by
  rcases le_or_gt b 1.5 with f|f
  · exact paid6 hp o (by linarith) (by linarith) t f
  exact reduce (high hp o f.le) (by norm_num)

theorem moderate (hp : 1.13 ≤ h) (o : h ≤ b) :
    certifiedRate h b 1.0073 := by
  have ph : 0<h := by linarith
  rcases le_or_gt 1.26 b with top|top
  · exact reduce (upper ph o top) (by norm_num)
  rcases le_or_gt h 1.17 with a|a
  · rcases le_total (b-h) 0.002 with u|u
    · exact paid3 ph o hp a (by linarith) u
    simpa [certifiedRate,Shape13.second] using (paid Shape13.second_ok (h:=h)
      (by norm_num [Shape13.second];linarith) (by norm_num [Shape13.second];linarith)
      (by norm_num [Shape13.second];linarith) top.le).1
  rcases le_or_gt h 1.25 with l|l
  · rcases le_total (b-h) 0.01 with u|u
    · exact paid4 ph o a.le l (by linarith) u
    exact Shape13.gap (by linarith) l (by linarith) top.le
  exact paid5 ph o l.le (by linarith) (by linarith) (by linarith)

theorem middle (hp : 1.11773 ≤ h) (o : h ≤ b) :
    certifiedRate h b 1.0072247 := by
  have ph : 0<h := by linarith
  rcases le_or_gt 1.26 b with top|top
  · exact reduce (upper ph o top) (by norm_num)
  rcases le_or_gt h 1.118 with a|a
  · rcases le_total (b-h) 0.00001 with u|u
    · exact reduce (paid0 ph o hp a (by linarith) u) (by norm_num)
    exact getF (by linarith) a (by linarith) top.le
  rcases le_or_gt h 1.12 with l|l
  · rcases le_total (b-h) 0.00005 with u|u
    · exact reduce (paid1 ph o a.le l (by linarith) u) (by norm_num)
    exact reduce (getG (by linarith) l (by linarith) top.le) (by norm_num)
  rcases le_or_gt h 1.13 with k|k
  · rcases le_total (b-h) 0.0002 with u|u
    · exact reduce (paid2 ph o l.le k (by linarith) u) (by norm_num)
    exact reduce (getH (by linarith) k (by linarith) top.le) (by norm_num)
  exact reduce (moderate k.le o) (by norm_num)

def critical (h b : ℝ) := 1.11727 ≤ h ∧ h ≤ 1.11773 ∧ b-h ≤ 0.0001

theorem other (hp : 1.095 ≤ h) (o : h ≤ b) (nc : ¬critical h b) :
    certifiedRate h b 1.00722417 := by
  rcases le_or_gt 1.26 b with t|t
  · exact reduce (upper (by linarith) o t) (by norm_num)
  rcases le_or_gt h 1.11727 with a|a
  · exact getM hp a (by linarith) t.le
  rcases le_or_gt 1.11773 h with l|l
  · exact reduce (middle l o) (by norm_num)
  have big := lt_of_not_ge (fun k => nc ⟨a.le,l.le,k⟩)
  exact reduce (getW a.le l.le (by linarith) t.le) (by norm_num)

theorem short (hp : 0<h) (o : h ≤ b) (l : h ≤ 1.095) :
    certifiedRate h b 1.007226 := by
  rcases le_or_gt 1.26 b with t|t
  · exact reduce (upper hp o t) (by norm_num)
  rcases le_or_gt h 1.0595 with k|k
  · exact reduce (low hp o k t.le) (by norm_num)
  exact reduce (getE k.le l (by linarith) t.le) (by norm_num)
#print axioms short
#print axioms middle
#print axioms tall
#print axioms other
end Five.Tube14
