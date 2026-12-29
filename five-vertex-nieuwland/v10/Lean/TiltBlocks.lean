import TiltFailure
/-! Each failure uses two rows on each of the opposite faces.
The host frame and the moving horizontal axis are held fixed. -/
namespace Five.Lift10.Examples
open Blocker
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

def proof34693 : Proof :=
  ⟨7,false,
   ⟨false,false,false,false,2,true,3,true⟩,
   ⟨true,false,false,true,2,true,4,false⟩,
   ⟨true,false,false,false,2,true,4,true⟩,
   ⟨false,true,true,false,0,false,4,true⟩⟩
theorem failed34693 : forbids box34693 view34693 proof34693 := by decide +kernel
theorem independent_shifts34693 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box34693 (side box34693 proof34693.i s) view34693 t w :=
  real_impossible (p:=proof34693) (B:=box34693) (v:=view34693) failed34693
#print axioms independent_shifts34693

def proof10523 : Proof :=
  ⟨7,false,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨false,true,true,false,4,true,3,false⟩,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨true,false,false,true,4,false,2,true⟩⟩
theorem failed10523 : forbids box10523 view10523 proof10523 := by decide +kernel
theorem independent_shifts10523 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box10523 (side box10523 proof10523.i s) view10523 t w :=
  real_impossible (p:=proof10523) (B:=box10523) (v:=view10523) failed10523
#print axioms independent_shifts10523

def proof45594 : Proof :=
  ⟨7,true,
   ⟨false,false,false,false,4,false,2,false⟩,
   ⟨false,true,true,false,4,true,2,false⟩,
   ⟨true,false,false,false,4,false,2,false⟩,
   ⟨false,true,true,false,3,true,2,false⟩⟩
theorem failed45594 : forbids box45594 view45594 proof45594 := by decide +kernel
theorem independent_shifts45594 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box45594 (side box45594 proof45594.i s) view45594 t w :=
  real_impossible (p:=proof45594) (B:=box45594) (v:=view45594) failed45594
#print axioms independent_shifts45594

def proof25527 : Proof :=
  ⟨7,true,
   ⟨true,false,false,false,4,false,2,false⟩,
   ⟨true,false,false,true,4,false,2,true⟩,
   ⟨false,true,true,false,4,true,2,false⟩,
   ⟨false,true,true,true,4,true,2,true⟩⟩
theorem failed25527 : forbids box25527 view25527 proof25527 := by decide +kernel
theorem independent_shifts25527 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box25527 (side box25527 proof25527.i s) view25527 t w :=
  real_impossible (p:=proof25527) (B:=box25527) (v:=view25527) failed25527
#print axioms independent_shifts25527

def proof22052 : Proof :=
  ⟨7,true,
   ⟨true,false,false,true,2,false,4,true⟩,
   ⟨false,false,true,true,2,true,4,true⟩,
   ⟨false,false,false,false,2,false,4,false⟩,
   ⟨false,true,true,false,2,true,4,false⟩⟩
theorem failed22052 : forbids box22052 view22052 proof22052 := by decide +kernel
theorem independent_shifts22052 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box22052 (side box22052 proof22052.i s) view22052 t w :=
  real_impossible (p:=proof22052) (B:=box22052) (v:=view22052) failed22052
#print axioms independent_shifts22052

def proof10219 : Proof :=
  ⟨7,false,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨false,true,true,false,4,true,3,false⟩,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨true,false,false,true,4,false,2,true⟩⟩
theorem failed10219 : forbids box10219 view10219 proof10219 := by decide +kernel
theorem independent_shifts10219 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box10219 (side box10219 proof10219.i s) view10219 t w :=
  real_impossible (p:=proof10219) (B:=box10219) (v:=view10219) failed10219
#print axioms independent_shifts10219

def proof10239 : Proof :=
  ⟨6,true,
   ⟨false,false,false,false,3,false,4,false⟩,
   ⟨false,true,true,false,3,true,4,false⟩,
   ⟨false,false,false,false,4,false,4,false⟩,
   ⟨true,false,false,true,4,false,2,true⟩⟩
theorem failed10239 : forbids box10239 view10239 proof10239 := by decide +kernel
theorem independent_shifts10239 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box10239 (side box10239 proof10239.i s) view10239 t w :=
  real_impossible (p:=proof10239) (B:=box10239) (v:=view10239) failed10239
#print axioms independent_shifts10239

def proof9462 : Proof :=
  ⟨7,false,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨false,true,true,false,4,true,3,false⟩,
   ⟨false,false,false,false,4,false,3,false⟩,
   ⟨true,false,false,true,4,false,2,true⟩⟩
theorem failed9462 : forbids box9462 view9462 proof9462 := by decide +kernel
theorem independent_shifts9462 :
    ¬ ∃ t : ℝ, ∀ s : Bool, ∃ w : ℝ, supports box9462 (side box9462 proof9462.i s) view9462 t w :=
  real_impossible (p:=proof9462) (B:=box9462) (v:=view9462) failed9462
#print axioms independent_shifts9462
end Five.Lift10.Examples
