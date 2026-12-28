import Labels
noncomputable section
namespace Tetra

theorem six {e : Edges} (rd : RegularData e) (u : Row) :
    energy e u = -(u 0*u 1*e 0 1 + u 0*u 2*e 0 2 + u 0*u 3*e 0 3 +
      u 1*u 2*e 1 2 + u 1*u 3*e 1 3 + u 2*u 3*e 2 3) := by
  simp only [energy,Fin.sum_univ_four,rd.1,rd.2 1 0,rd.2 2 0,rd.2 3 0,
    rd.2 2 1,rd.2 3 1,rd.2 3 2]
  ring

def e₀ : Row := ![1,0,0,0]
def e₁ : Row := ![0,1,0,0]
def e₂ : Row := ![0,0,1,0]
def e₃ : Row := ![0,0,0,1]

end Tetra
