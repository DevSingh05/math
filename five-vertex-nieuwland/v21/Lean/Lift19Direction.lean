import Lift19
/-! Geometry of an orthogonal two-row frame that annihilates the pole
chord. In the crossing chart the projected triangle never degenerates. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Gram18 (Tri axis ray project send good)
open Grid16 (length2)
open Add18 (sq)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 39000
variable {a h d e t k s x y u p q v : ℝ} {c f : Space}

lemma gram {z : Tri} (pos : ∀ x y : ℝ, x≠0 ∨ y≠0 → 0<poly z x y) : good z := by
  have a : 0<z 2 := by simpa [poly] using pos 1 0 (.inl one_ne_zero)
  have b : 0<z 1 := by simpa [poly] using pos 0 1 (.inr one_ne_zero)
  have w := pos 1 (-1) (.inl one_ne_zero)
  have u := pos (-(z 2+z 1-z 0)) (2*z 2) (.inr (by positivity))
  unfold poly at w u
  simp only [good,Gram18.form,Fin.sum_univ_three]
  refine ⟨by linarith only [a,b,w],?_⟩
  apply pos_of_mul_pos_right _ a.le
  linarith only [u]

lemma split_norm (o : Ortho2 c f) (pt : 0<t)
    (a1 : ⟪c,axis d e t⟫=0) (a2 : ⟪f,axis d e t⟫=0) (v : Space) :
    sq c f v=‖project d e t v‖^2 := by
  obtain ⟨E,p,q⟩ := Tetra.Expansion.extend o
  have ax : ⟪axis d e t,E 2⟫^2=length2 d e t := by
    have a : ‖axis d e t‖^2=length2 d e t := by
      rw [←real_inner_self_eq_norm_sq,Shadow9.dot];simp [axis,length2];ring
    rw [←E.sum_sq_inner_right,Fin.sum_univ_three,p,q,a1,a2,real_inner_comm (axis d e t) (E 2)] at a
    linarith only [a]
  have w : ⟪axis d e t,v⟫=⟪axis d e t,E 2⟫*⟪E 2,v⟫ := by
    rw [←E.sum_inner_mul_inner (axis d e t) v,Fin.sum_univ_three,p,q,real_inner_comm c (axis d e t),
      real_inner_comm f (axis d e t),a1,a2,zero_mul,zero_mul,zero_add,zero_add]
  apply mul_left_cancel₀ (show length2 d e t ≠ 0 by unfold length2;positivity)
  rw [Gram18.length d e pt,w,mul_pow,ax]
  have n := E.sum_sq_inner_right v
  rw [Fin.sum_univ_three,p,q] at n
  unfold Add18.sq
  linarith only [congrArg (fun r => length2 d e t*r) n]

lemma projected (d e t a h i j : ℝ) :
    project d e t (i • F+j • ray a h)=i • project d e t F+j • project d e t (ray a h) := by
  simp only [project,inner_add_right,real_inner_smul_right,smul_sub,add_div,add_smul,
    mul_div_assoc,mul_smul]
  abel

lemma independent (ph : 0<h) (pt : 0<t) (d e a : ℝ) (ne : x≠0 ∨ y≠0) :
    0 < ‖x • project d e t F + y • project d e t (ray a h)‖^2 := by
  apply sq_pos_of_ne_zero
  rw [norm_ne_zero_iff]
  intro no
  let A := send a h d e t F (ray a h)
  have s := congrArg A no
  have z : A (axis d e t)=0 := Gram18.kernel _ _ _ _ pt _ _
  have g : A F=F := Gram18.mark _ _ _ _ _ _ _
  have r : A (ray a h)=ray a h := Gram18.last _ _ _ _ ph _ _
  rw [map_add,map_smul,map_smul,Gram18.projection A z,Gram18.projection A z,g,r,map_zero] at s
  have w := congrArg (fun x : Space => x 1) s
  have k := congrArg (fun x : Space => x 0) s
  simp [F,ray] at w k
  have b : y=0 := by rcases w with m|m;exact m;exact False.elim (ph.ne' m)
  rw [b] at k
  simp at k
  exact ne.elim (fun h => h k) (fun h => h b)
#print axioms gram
#print axioms split_norm
#print axioms independent
end Five.Lift19
