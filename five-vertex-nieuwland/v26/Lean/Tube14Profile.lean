import Tube14Zone0
import Tube14Zone1
import Tube14Zone2
import Tube14Zone3
import Tube14Zone4
import Tube14Zone5
import Tube14Zone6
import Tube14Zone7
import Tube14Zone8
import Tube14Zone9
import Tube14Zone10
import Tube14Zone11
import Tube14Zone12

/-! Quantitative slack on either side of the critical height cell.
The two pole heights are independent throughout. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Box7 Real
open Shape13 (body Spec valid paid)
open Shape13.Board (taller inside)
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000

def certifiedRate (h b r : ℝ) := r ≤ number (hull (body h b))

lemma from_view {h b r : ℝ} (p : 0<h) (pr : 0<r)
    (w : Witness (body h b) r) : certifiedRate h b r :=
  Five.lower (Ana12.full (by norm_num) p) pr w

lemma reduce {h b r s : ℝ} (m : certifiedRate h b r) (k : s ≤ r) :
    certifiedRate h b s := k.trans m

def ticketF : Spec := ⟨1.117,1.118,0.00001,0.000005,1.0072247,false⟩
theorem okF : valid ticketF := by decide +kernel
def ticketG : Spec := ⟨1.11,1.12,0.00005,0.00003,1.007226,false⟩
theorem okG : valid ticketG := by decide +kernel
def ticketH : Spec := ⟨1.10,1.13,0.0002,0.0001,1.007228,false⟩
theorem okH : valid ticketH := by decide +kernel
def ticketW : Spec := ⟨1.11727,1.11773,0.00005,0.00003,1.007229,false⟩
theorem okW : valid ticketW := by decide +kernel
def ticketM : Spec := ⟨1.095,1.11727,0,0,1.00722417,false⟩
theorem okM : valid ticketM := by decide +kernel
def ticketE : Spec := ⟨1.0595,1.095,0,0,1.00725,true⟩
theorem okE : valid ticketE := by decide +kernel

theorem low {h b : ℝ} (ph : 0<h) (ord : h ≤ b) (u : h ≤ 1.0595) (top : b ≤ 1.26) :
    certifiedRate h b (2509/2491) :=
  (Ana12.asymmetric (e:=1) (x:=0) (y:=0) (u:=0) (v:=0) (r:=0) (t:=0)
      (by norm_num) ph (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)).2.1

theorem getF {h b : ℝ} (l : 1.117 ≤ h) (t : h ≤ 1.118) (e : h+0.00001 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.0072247 := by
  have k := (paid okF (h:=h) (by norm_num [ticketF] at l ⊢;exact l)
    (by norm_num [ticketF] at t ⊢;exact t)
    (by norm_num [ticketF] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketF] at k ⊢
  exact k

theorem getG {h b : ℝ} (l : 1.11 ≤ h) (t : h ≤ 1.12) (e : h+0.00005 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.007226 := by
  have k := (paid okG (h:=h) (by norm_num [ticketG] at l ⊢;exact l)
    (by norm_num [ticketG] at t ⊢;exact t)
    (by norm_num [ticketG] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketG] at k ⊢
  exact k

theorem getH {h b : ℝ} (l : 1.10 ≤ h) (t : h ≤ 1.13) (e : h+0.0002 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.007228 := by
  have k := (paid okH (h:=h) (by norm_num [ticketH] at l ⊢;exact l)
    (by norm_num [ticketH] at t ⊢;exact t)
    (by norm_num [ticketH] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketH] at k ⊢
  exact k

theorem getW {h b : ℝ} (l : 1.11727 ≤ h) (t : h ≤ 1.11773) (e : h+0.00005 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.007229 := by
  have k := (paid okW (h:=h) (by norm_num [ticketW] at l ⊢;exact l)
    (by norm_num [ticketW] at t ⊢;exact t)
    (by norm_num [ticketW] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketW] at k ⊢
  exact k

theorem getM {h b : ℝ} (l : 1.095 ≤ h) (t : h ≤ 1.11727) (e : h+0 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.00722417 := by
  have k := (paid okM (h:=h) (by norm_num [ticketM] at l ⊢;exact l)
    (by norm_num [ticketM] at t ⊢;exact t)
    (by norm_num [ticketM] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketM] at k ⊢
  exact k

theorem getE {h b : ℝ} (l : 1.0595 ≤ h) (t : h ≤ 1.095) (e : h+0 ≤ b) (top : b ≤ 1.26) :
    certifiedRate h b 1.00725 := by
  have k := (paid okE (h:=h) (by norm_num [ticketE] at l ⊢;exact l)
    (by norm_num [ticketE] at t ⊢;exact t)
    (by norm_num [ticketE] at e ⊢;exact e) top).1
  unfold certifiedRate
  norm_num [ticketE] at k ⊢
  exact k

theorem paid0 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.11773 ≤ h) (t : h ≤ 1.118) (_p : 0 ≤ b-h) (q : b-h ≤ 0.00001) :
    certifiedRate h b 1.007228 := by
  have k := zone0 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid1 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.118 ≤ h) (t : h ≤ 1.12) (_p : 0 ≤ b-h) (q : b-h ≤ 0.00005) :
    certifiedRate h b 1.007228 := by
  have k := zone1 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid2 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.12 ≤ h) (t : h ≤ 1.13) (_p : 0 ≤ b-h) (q : b-h ≤ 0.0002) :
    certifiedRate h b 1.007228 := by
  have k := zone2 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid3 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.13 ≤ h) (t : h ≤ 1.17) (_p : 0 ≤ b-h) (q : b-h ≤ 0.002) :
    certifiedRate h b 1.0073 := by
  have k := zone3 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid4 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.17 ≤ h) (t : h ≤ 1.25) (_p : 0 ≤ b-h) (q : b-h ≤ 0.01) :
    certifiedRate h b 1.0073 := by
  have k := zone4 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid5 {h b : ℝ} (ph : 0<h) (_ord : h ≤ b)
    (l : 1.25 ≤ h) (t : h ≤ 1.26) (_p : 0 ≤ b-h) (q : b-h ≤ 0.01) :
    certifiedRate h b 1.0073 := by
  have k := zone5 h (b-h) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inr rfl)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid6 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 1.5) (p : 1.26 ≤ b) (q : b ≤ 1.5) :
    certifiedRate h b 1.00732 := by
  have k := zone6 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid7 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 2) (p : 1.5 ≤ b) (q : b ≤ 2) :
    certifiedRate h b 1.0075 := by
  have k := zone7 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid8 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 3) (p : 2 ≤ b) (q : b ≤ 3) :
    certifiedRate h b 1.0075 := by
  have k := zone8 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid9 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 4) (p : 3 ≤ b) (q : b ≤ 4) :
    certifiedRate h b 1.01 := by
  have k := zone9 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid10 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 6) (p : 4 ≤ b) (q : b ≤ 6) :
    certifiedRate h b 1.01 := by
  have k := zone10 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid11 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 9) (p : 6 ≤ b) (q : b ≤ 9) :
    certifiedRate h b 1.01 := by
  have k := zone11 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k
theorem paid12 {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (_l : 0 ≤ h) (t : h ≤ 15) (p : 9 ≤ b) (q : b ≤ 15) :
    certifiedRate h b 1.01 := by
  have k := zone12 h (b) (by norm_num [inside];constructor <;> constructor <;> linarith)
    (.inl ord)
  apply from_view ph (by norm_num)
  norm_num [Cam.D,taller] at k ⊢
  exact k

#print axioms getM
#print axioms paid6
end Five.Tube14
