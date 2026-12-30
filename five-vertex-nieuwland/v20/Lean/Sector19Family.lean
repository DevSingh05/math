import Sector19Choice
/-! Fixed rational fractions with 32 vertex checks for each sector. -/
namespace Five.Sector19
set_option maxHeartbeats 11500000
set_option maxRecDepth 40000
def central : Rule := ⟨0.49,0.97,1.28,0.01,0.01,-0.1,2,0.166,0.06,0.249,1.008⟩
def close : Rule := ⟨0.45,0.85,1.6,0.02,0.02,-0.2,2,0.243,0.129,0.326,1.008⟩
def upper : Rule := ⟨0.4,0.75,2,0.04,0.04,-0.3,4,0.219,0.133,0.246,1.008⟩
def broad : Rule := ⟨0.4,0.75,2,0.08,0.08,-0.4,2.25,0.278,0.161,0.303,1.008⟩
def deep : Rule := ⟨0.4,0.75,2,0.05,0.05,-0.3,2.25,0.278,0.163,0.31,1.035⟩
def wide : Rule := ⟨0.35,0.65,2.5,0.07,0.07,-0.5,4,0.264,0.168,0.247,1.04⟩
def long : Rule := ⟨0.4,0.75,3,0.07,0.07,-0.5,6.25,0.185,0.099,0.191,1.1⟩
theorem c0 : verified central := by decide +kernel
theorem c1 : verified close := by decide +kernel
theorem c2 : verified upper := by decide +kernel
theorem c3 : verified broad := by decide +kernel
theorem c4 : verified deep := by decide +kernel
theorem c5 : verified wide := by decide +kernel
theorem c6 : verified long := by decide +kernel
#print axioms c0
#print axioms c6
end Five.Sector19
