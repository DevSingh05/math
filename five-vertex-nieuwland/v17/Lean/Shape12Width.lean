import Shape12Rays
/-! Counting support changes, including all ties. -/
noncomputable section
namespace Five.Shape12
open Tetra
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

abbrev Coordinate := Vertex → ℝ
variable {X Y : Coordinate}
def raw (X Y : Coordinate) (a : Arrow) (k : Vertex) : ℝ := sx a*X k+sy a*Y k
def top (X Y : Coordinate) (a : Arrow) (k : Vertex) := ∀ j, raw X Y a j ≤ raw X Y a k
def depart (X Y : Coordinate) (a : Arrow) (k : Vertex) :=
  top X Y a k ∧ ¬top X Y (step a) k

lemma stay {a b : Arrow} {k : Vertex} (order : inside a b)
    (ha : top X Y a k) (hb : top X Y b k) : top X Y (step a) k := by
  obtain ⟨d,p,q⟩ := order
  intro j
  have dp : (0:ℝ) < det a b := by exact_mod_cast d
  have pp : (0:ℝ) ≤ det (step a) b := by exact_mod_cast p
  have qp : (0:ℝ) < det a (step a) := by exact_mod_cast q
  apply le_of_mul_le_mul_left _ dp
  unfold raw
  rw [det_identity,det_identity]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha j) pp) (mul_le_mul_of_nonneg_left (hb j) qp.le)

def val (X Y : Coordinate) (i : D) (k : Vertex) := ax i*X k+ay i*Y k
lemma block (i : D) (d : ∀ a b,(X a-X b)^2+(Y a-Y b)^2 ≤ 1)
    (h : ∀ i : D, ∃ a b, cost i ≤ val X Y i a-val X Y i b) :
    ∃ b k, depart X Y (i,b) k := by
  by_contra bad
  have hold (b k) (t : top X Y (i,b) k) : top X Y (step (i,b)) k :=
    by_contradiction fun p => bad ⟨b,k,t,p⟩
  obtain ⟨j,_,u⟩ := Finset.exists_max_image Finset.univ (raw X Y (i,true)) Finset.univ_nonempty
  obtain ⟨k,_,l⟩ := Finset.exists_max_image Finset.univ (raw X Y (i,false)) Finset.univ_nonempty
  have h1 : top X Y (i,true) j := fun m => u m (Finset.mem_univ _)
  have h2 : top X Y (i,false) k := fun m => l m (Finset.mem_univ _)
  have e (j) : (dn i:ℝ)*val X Y i j = raw X Y (i,true) j := by
    have g := dp i
    simp only [val,ax,ay,raw,sx,sy,ite_true]
    field_simp
  have w (j) : (dn (next i):ℝ)*(turn i:ℝ)*val X Y (next i) j =
      raw X Y (step (i,true)) j := by
    have g := dp (next i)
    by_cases a : i=5
    · simp [step,val,ax,ay,raw,sx,sy,turn,a]
      subst i;have g := dp (next 5)
      field_simp;ring
    simp [step,val,ax,ay,raw,sx,sy,turn,a]
    field_simp
  have f (j) : raw X Y (i,false) j = -raw X Y (i,true) j := by
    simp [raw,sx,sy];ring
  have g (j) : raw X Y (step (i,false)) j = -raw X Y (step (i,true)) j := by
    by_cases a : i=5 <;> simp [raw,sx,sy,step,a] <;> ring
  have low : cost i ≤ ax i*(X j-X k)+ay i*(Y j-Y k) := by
    obtain ⟨a,b,c⟩ := h i
    have v := h1 a
    have z := h2 b
    rw [f,f] at z
    rw [←e,←e] at z v
    apply le_trans c
    apply le_of_mul_le_mul_left _ (dp i)
    unfold val at v z ⊢
    linarith only [v,z]
  apply no_adjacent (d j k) low
  obtain ⟨a,b,c⟩ := h (next i)
  have v := hold _ _ h1
  have z := hold _ _ h2
  have s : (turn i:ℝ) = 1 ∨ (turn i:ℝ) = -1 := by unfold turn;split <;> norm_num
  rcases s with s|s
  · have v := v a
    have z := z b
    rw [g,g] at z
    rw [←w,←w] at z v
    rw [s] at z v ⊢
    apply le_trans c
    apply le_of_mul_le_mul_left _ (dp (next i))
    unfold val at v z ⊢
    linarith only [v,z]
  · have v := v b
    have z := z a
    rw [g,g] at z
    rw [←w,←w] at z v
    rw [s] at z v ⊢
    apply le_trans c
    apply le_of_mul_le_mul_left _ (dp (next i))
    unfold val at v z ⊢
    linarith only [v,z]

theorem narrow (X Y : Coordinate) (x0 : X 0=0) (x1 : X 1=1)
    (y0 : Y 0=0) (y1 : Y 1=0)
    (d : ∀ a b,(X a-X b)^2+(Y a-Y b)^2 ≤ 1) :
    ∃ i : D, i ≠ 0 ∧ ∀ a b, val X Y i a-val X Y i b < 0.9510566 := by
  by_contra! bad
  have gap (i : D) : ∃ a b, cost i ≤ val X Y i a-val X Y i b := by
    by_cases f : i=0
    · subst i
      exact ⟨1,0,by norm_num [val,ax,ay,nx,ny,dn,cost,key,x0,y0,x1,y1]⟩
    obtain ⟨a,b,t⟩ := bad i f
    have eq : cost i=0.9510566 := by fin_cases i <;> first | contradiction | norm_num [cost,key]
    exact ⟨a,b,eq.symm ▸ t⟩
  choose s p hp using fun i => block i d gap
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have g := hp i
    rw [eq] at g
    rcases sorted (i,s i) (j,s j) ne with a|a
    · exact g.2 (stay a g.1 (hp j).1)
    · exact (hp j).2 (stay a (hp j).1 g.1)
  have u := Fintype.card_le_of_injective p inj
  norm_num [D,Vertex] at u
#print axioms narrow
end Five.Shape12
