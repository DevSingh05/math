import Gram18Form
/-! View the triangle along the line through the poles and send its
three vertices to the original triangle in a selected order. -/
noncomputable section
namespace Five.Gram18
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000
variable {a h d e t : ℝ} {P : Solid}
def axis (d e t : ℝ) : Space := !₂[d,e,t]
def basepoint (a h : ℝ) : Fin 3 → Space := ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0]]
def ray (a h : ℝ) : Space := !₂[a,h,0]

def send (a h d e t : ℝ) (X Y : Space) : End3 :=
  let ix := fun i : Fin 3 => (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap
  let U := ix 0 - (d/t) • ix 2
  let V := h⁻¹ • (ix 1 - (e/t) • ix 2)
  (U-a • V).smulRight X + V.smulRight Y

lemma sent (a h d e t : ℝ) (X Y v : Space) :
    send a h d e t X Y v =
      (v 0-d/t*v 2-a*(h⁻¹*(v 1-e/t*v 2))) • X+(h⁻¹*(v 1-e/t*v 2)) • Y := by
  simp [send]

lemma kernel (a h d e : ℝ) (pt : 0<t) (X Y : Space) :
    send a h d e t X Y (axis d e t)=0 := by
  rw [sent]
  simp [axis,div_mul_cancel₀ _ pt.ne']
lemma mark (a h d e t : ℝ) (X Y : Space) : send a h d e t X Y F=X := by
  rw [sent];simp [F]
lemma last (a d e t : ℝ) (ph : 0<h) (X Y : Space) :
    send a h d e t X Y (ray a h)=Y := by
  rw [sent];simp [ray,inv_mul_cancel₀ ph.ne']

lemma extend_map (m : Meets P) (M : End3) (z : Space)
    (g : M (P 4-P 3)=0) (b : ∀ i ∈ base, M (P i)+z ∈ hull P) :
    ∀ i, M (P i)+z ∈ hull P := by
  obtain ⟨t,k⟩ := m
  have cv : Convex ℝ {x | M x+z ∈ hull P} := by
    intro u p v q a b f h l
    change M u+z ∈ hull P at p
    change M v+z ∈ hull P at q
    change M (a • u+b • v)+z ∈ hull P
    have e := (convex_convexHull ℝ _) p q f h l
    rw [map_add,map_smul,map_smul]
    rwa [smul_add,smul_add,add_add_add_comm,←add_smul,l,one_smul] at e
  have s : convexHull ℝ (P '' (↑base : Set Vertex)) ⊆ {x | M x+z ∈ hull P} := by
    refine convexHull_min ?_ cv
    rintro _ ⟨i,hi,rfl⟩;exact b i hi
  have r : M (P 3+t • (P 4-P 3))+z ∈ hull P := s k
  rw [map_add,map_smul,g,smul_zero,add_zero] at r
  rw [map_sub,sub_eq_zero] at g
  intro i;fin_cases i
  · exact b 0 (by decide)
  · exact b 1 (by decide)
  · exact b 2 (by decide)
  · exact r
  · exact (show M (P 4)+z ∈ hull P by rw [g];exact r)

variable {x y u p q v : ℝ}
lemma on_all (m : Cross a h x y u p q v) (σ : Order) :
    let P := family a h x y u p q v
    let W := basepoint a h ∘ σ
    let M := send a h (p-x) (q-y) (u+v) (W 1-W 0) (W 2-W 0)
    ∀ i, M (P i)+W 0 ∈ hull P := by
  intro P W M
  have w (i) : W i ∈ hull P := by
    apply subset_convexHull
    have u (j : Fin 3) : P j.castSucc.castSucc=basepoint a h j := by fin_cases j <;> rfl
    exact ⟨(σ i).castSucc.castSucc,u (σ i)⟩
  apply extend_map m.meet
  · have f : P 4-P 3=axis (p-x) (q-y) (u+v) := by
      ext j;fin_cases j <;> simp [P,family,axis,add_comm]
    rw [f];exact kernel _ _ _ _ (add_pos m.pu m.pv) _ _
  intro i hi
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · have o : P 0=0 := by ext j;fin_cases j <;> rfl
    change M (P 0)+W 0 ∈ hull P
    rw [o,map_zero,zero_add];exact w 0
  · change M F+W 0 ∈ hull P
    rw [show M F=W 1-W 0 from mark _ _ _ _ _ _ _,sub_add_cancel];exact w 1
  change M (ray a h)+W 0 ∈ hull P
  rw [show M (ray a h)=W 2-W 0 from last _ _ _ _ m.ph _ _,sub_add_cancel];exact w 2
#print axioms on_all
end Five.Gram18
