import Passage26
import Center27Gate
/-! A strip uses one ordered pair of pole heights. It may abut the
diagonal. The ends of the two height intervals need not coincide. -/
noncomputable section
namespace Five.Center27
open Tetra FourVertex Oblique14 Cells Cam
open Center26 (width Band)
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000

def Strip (i j k : ℤ) :=
  ∀ {a h x y u p q v : ℝ}, h≤0.866025404 → width a h x y p q ≤ 0.00001 →
    0<u → u≤v → i≤1000000*u → 1000000*u≤j → 1000000*v≤k →
    1.00722384 ≤ number (hull (family a h x y u p q v))

variable {i j k l m : ℤ}

theorem piece (ok : covers (cell i k i j 10)) : Strip i j k := by
  intro a h x y u p q v cap close pu seq lo hi hv
  simp only [width,max_le_iff,abs_le] at close
  have f : region (cell i k i j 10) (Trial16.view a h x y u p q v) := by
    intro z
    fin_cases z <;> norm_num [cell,Trial16.view] <;> constructor <;>
      linarith only [cap,close,lo,hi,hv,seq]
  obtain ⟨w,b,c⟩ := anchoring f
  have g := ok b c (show 0≤v + -u by linarith only [seq])
  have ph : 0<h := by linarith only [close]
  have full : Meter.Full (family a h x y u p q v) := Oblique14.full ph pu
  rw [Trial16.view_eq] at g
  have dim : Meter.Full (family a h x y u p q v ∘ Equiv.swap 3 4) := by
    unfold Meter.Full;rw [Meter.reindex];exact full
  have f := Five.lower dim (by norm_num) g
  rwa [Meter.reindex] at f

lemma extend {c : Camera} (A : Strip i j k)
    (B : checked (cell k l i j 10) c ∧ rich (cell k l i j 10)) : Strip i j l := by
  intro a h x y u p q v cap close pu seq lo hi hv
  rcases le_total (1000000*v) (k:ℝ) with e|e
  · exact A cap close pu seq lo hi e
  have ext : Band k l i j 10 :=
    Center26.one (Twin11.leaf c B.1 B.2)
  exact ext cap (by norm_num;linarith only [close]) e hv lo hi

lemma join (a : Strip i j k) (b : Strip j m k) : Strip i m k := by
  intro A h x y u p q v cap close pu seq lo hi hv
  rcases le_total (1000000*u) (j:ℝ) with f|f
  · exact a cap close pu seq lo f hv
  exact b cap close pu seq f hi hv
#print axioms piece
#print axioms extend
#print axioms join
end Five.Center27
