import FiniteFive
/-! Fit a projected copy into a triangle. The three side extrema may
come from different vertices. No search over translations is needed. -/
noncomputable section
namespace Five.EndView
open Tetra FourVertex Meter Tetra.Expansion Cells
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

abbrev Val := Vertex → ℝ

def fee (a h : ℝ) (X Y : Val) (i j k : Vertex) :=
  h*(X j-X i)+a*Y i+(1-a)*Y j-Y k

def clears (a h s : ℝ) (X Y : Val) : Prop :=
  ∀ i j k, s * fee a h X Y i j k ≤ h

theorem shift {a h s : ℝ} {X Y : Val} (ph : 0 < h) :
    clears a h s X Y ↔ ∃ T U : ℝ, ∀ i,
      0 ≤ s*Y i+U ∧ a*(s*Y i+U) ≤ h*(s*X i+T) ∧
        h*(s*X i+T)+(1-a)*(s*Y i+U) ≤ h := by
  constructor
  · intro ok
    obtain ⟨i,_,l⟩ := Finset.exists_max_image Finset.univ
      (fun i => a*(s*Y i)-h*(s*X i)) Finset.univ_nonempty
    obtain ⟨k,_,u⟩ := Finset.exists_min_image Finset.univ (fun k => s*Y k) Finset.univ_nonempty
    let U := -(s*Y k)
    let T := (a*(s*Y i+U)-h*(s*X i))/h
    have e : h*T = a*(s*Y i+U)-h*(s*X i) := mul_div_cancel₀ _ ph.ne'
    refine ⟨T,U,fun j => ?_⟩
    have d := ok i j k
    unfold fee at d
    unfold U at e ⊢
    exact ⟨by linarith only [u j (Finset.mem_univ _)],
      by linarith only [l j (Finset.mem_univ _),e],
      by linarith only [d,e]⟩
  · rintro ⟨T,U,g⟩ i j k
    unfold fee
    linarith only [(g k).1,(g i).2.1,(g j).2.2]

theorem apply_shift {P : Solid} {A B C D : Space} {a h s : ℝ} {X Y : Val}
    (host : Ortho2 A B) (plug : Ortho2 C D)
    (o : ((0,0):Plane) ∈ panel P A B) (e : ((1,0):Plane) ∈ panel P A B)
    (f : (a,h) ∈ panel P A B) (ph : 0 < h)
    (eq : ∀ i, shot C D (P i) = (X i,Y i)) (ok : clears a h s X Y) : Witness P s := by
  obtain ⟨t,u,p⟩ := (shift ph).mp ok
  refine ⟨A,B,C,D,(t,u),host,plug,?_⟩
  intro i
  rw [eq]
  apply triangle (convex_convexHull ℝ _) _ _ _ o e f
  · simpa [area] using ph
  · simpa [area] using (p i).1
  · simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [(p i).2.2]
  · simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [(p i).2.1]

def turnX (x : Cells.E) (p q : ℝ) (i : Vertex) :=
  p*ix x 1 i + q*ix x 2 i
def turnY (x : Cells.E) (p q e : ℝ) (i : Vertex) :=
  e*(p*ix x 2 i - q*ix x 1 i)

theorem fit {x : Cells.E} {p q e s : ℝ} (hp : p^2+q^2=1) (he : e^2=1)
    (ph : 0 < x 1) (ok : clears (x 0) (x 1) s (turnX x p q) (turnY x p q e)) :
    Witness (geom x) s := by
  let A : Space := !₂[1,0,0]
  let B : Space := !₂[0,1,0]
  let C : Space := !₂[0,p,q]
  let D : Space := !₂[0,-e*q,e*p]
  have frame : Ortho2 C D := by
    simp only [C,D,Ortho2,Five.triple]
    refine ⟨by linarith only [hp],?_,by ring⟩
    linarith only [congrArg (fun t => t*(p^2+q^2)) he,hp]
  have proj (i : Vertex) : (ix x 0 i,ix x 1 i) ∈ panel (geom x) A B := by
    have h : shot A B (geom x i) = (ix x 0 i,ix x 1 i) := by
      rw [geom_eq];norm_num [shot,A,B,Flat.geom,Five.triple]
    rw [←h];exact corner i
  refine apply_shift (A:=A) (B:=B) (C:=C) (D:=D) (by simp only [A,B,Ortho2,Five.triple];norm_num)
    frame (proj 0) (proj 1) (proj 2) ph ?_ ok
  intro i
  rw [geom_eq];simp only [shot,C,D,Flat.geom,Five.triple,turnX,turnY]
  ext <;> ring

#print axioms shift
#print axioms fit
end Five.EndView
