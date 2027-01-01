import Center26A0
import Center26A1
import Center26A2
import Center26A3
import Center26A4
import Center26A5
import Center26B0
import Center26B1
import Center26B2
import Center26B3
import Center26B4
import Center26B5
import Center26Low
/-! Use either ordering of the poles, then join all closed intervals.
The lower pole may have any positive height up to the higher one. -/
namespace Five.Center26
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

lemma first : Range 645366 646500 10 := by
  have wing : Band 645366 646500 600000 645141 10 := join (join testB0 testB1) (join testB2 (join testB3 testB4))
  intro a h x y u p q v
  exact merge
    (cover (join (extend wing le_rfl (by decide)) (join testA0 testA1)) (by decide) (by decide))
    (cover (join (extend wing (by decide) le_rfl) (narrow (join testA2 testA3) (by decide)))
      (by decide) (by decide))

lemma second : Range 646500 647800 50 :=
  cover (join (join (join testB5 testB6) testB7) testA4) (by decide) (by decide)

lemma third : Range 647800 650000 113 :=
  cover (join (join (join testB8 testB9) testB10) testA5) (by decide) (by decide)

lemma fourth : Range 650000 681000 150 := by
  have wing : Band 650000 663000 600000 645141 150 := join (join testB11 testB12) testB13
  have more : Band 663000 681000 600000 645141 150 := join (join testB14 testB15) testB16
  intro a h x y u p q v
  exact merge
    (merge
      (cover (join (extend wing le_rfl (by decide)) testA6) (by decide) (by decide))
      (cover (join (extend wing (by decide) le_rfl) (narrow testA7 (by decide)))
        (by decide) (by decide)))
    (merge
      (merge
        (cover (join (extend more le_rfl (by decide)) (narrow (join testA8 testA9) (by decide)))
          (by decide) (by decide))
        (cover (join (extend more (by decide) (by decide)) (join testA10 testA11)) (by decide) (by decide)))
      (merge
        (cover (join (extend more (by decide) (by decide)) (join testA12 (join testA13 testA14)))
          (by decide) (by decide))
        (cover (join (extend more (by decide) le_rfl) (join testA15 (join testA16 testA17)))
          (by decide) (by decide))))

lemma fifth : Range 681000 702000 180 := by
  have wing : Band 681000 702000 600000 645141 180 := join testB17 testB18
  intro a h x y u p q v
  exact merge
    (cover (join (extend wing le_rfl (by decide)) testA18) (by decide) (by decide))
    (cover (join (extend wing (by decide) le_rfl) (narrow testA19 (by decide))) (by decide) (by decide))

lemma sixth : Range 702000 720000 275 :=
  cover (join testB19 testA20) (by decide) (by decide)
lemma seventh : Range 720000 745000 300 :=
  cover (join testB20 (join testA21 testA22)) (by decide) (by decide)
lemma eighth : Range 745000 770000 400 :=
  cover (join testB21 (join testA23 testA24)) (by decide) (by decide)
lemma ninth : Range 770000 800000 500 :=
  cover (join testB22 (join testA25 testA26)) (by decide) (by decide)
lemma tenth : Range 800000 840000 600 := cover testB23 (by decide) (by decide)
lemma eleventh : Range 840000 890000 800 := cover testB24 (by decide) (by decide)
lemma twelfth : Range 890000 950000 1000 := cover testB25 (by decide) (by decide)

theorem last : Range 720000 950000 300 :=
  merge (merge seventh (smaller eighth (by decide)))
    (merge (merge (smaller ninth (by decide)) (smaller tenth (by decide)))
      (merge (smaller eleventh (by decide)) (smaller twelfth (by decide))))

theorem upper : Range 650000 950000 150 :=
  merge (merge fourth (smaller fifth (by decide)))
    (merge (smaller sixth (by decide)) (smaller last (by decide)))

theorem middle : Range 647800 950000 113 := merge third (smaller upper (by decide))
theorem area : Range 645366 950000 10 :=
  merge first (merge (smaller second (by decide)) (smaller middle (by decide)))
#print axioms last
#print axioms upper
#print axioms middle
#print axioms area
end Five.Center26
