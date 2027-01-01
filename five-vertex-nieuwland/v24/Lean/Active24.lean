import Flex24
noncomputable section
namespace Five.Flex24
open Cost23 (base coeff slope val scalar control_of factor span plain)
open Tetra FourVertex Real Segment23 Opening23 Curve21
open Grid16 (unit)
set_option maxHeartbeats 13500000
set_option maxRecDepth 30000

variable (c : Pack) (i j k : Vertex)
lemma apex (h d e t α β r : ℝ) (u : unit β) :
    control |c.cam.X.2| (fun a => bill c i j k a h d e t α β r) := by
  apply control_of (factor (v:=c.cam.X.2) (span j k u))
  intro x y z
  simp only [bill,price,target,val,scalar,mix];ring

lemma alt (a d e t α β r : ℝ) (u : unit β) :
    control |c.cam.p.1| (fun h => bill c i j k a h d e t α β r) := by
  apply control_of (factor (v:=c.cam.p.1) (span k j u))
  intro x y z
  simp only [bill,price,target,val,scalar,mix];ring

lemma horizontal (a h e t α β r : ℝ) :
    control 0 (fun d => bill c i j k a h d e t α β r) := by
  apply plain
  intro x y z
  simp only [bill,price,target,val,scalar,mix];ring

lemma transverse (a h d t α β r : ℝ) :
    control 0 (fun e => bill c i j k a h d e t α β r) := by
  apply plain
  intro x y z
  simp only [bill,price,target,val,scalar,mix];ring

lemma vertical (a h d e α β r : ℝ) :
    control 0 (fun t => bill c i j k a h d e t α β r) := by
  apply plain
  intro x y z
  simp only [bill,price,target,val,scalar,mix];ring
#print axioms apex
#print axioms alt
#print axioms vertical
end Five.Flex24
