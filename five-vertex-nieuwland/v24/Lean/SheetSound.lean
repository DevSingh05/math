import AdaptiveSight
/-! The rational certificate controls all real points of the box.
The host is an arbitrary fixed realization in the parent. -/
noncomputable section
namespace Five.Lift10
open Tetra FourVertex Box7 Box7.Pack Atlas Cells CornerHull Diamond9
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

theorem blend {P Q U V : Solid} {v : View} {s t u d w e α β : ℝ}
    (lo : tiltFit v P U s u w) (hi : tiltFit v P V t d e)
    (a : 0 ≤ α) (b : 0 ≤ β) (unit : α+β=1)
    (line : ∀ i, U i 0 = Q i 0 ∧ V i 0 = Q i 0)
    (avg : ∀ i j, Q i j=α*U i j+β*V i j) :
    tiltFit v P Q (α*s+β*t) (α*u+β*d) (α*w+β*e) := by
  intro i
  have k := (convex_convexHull ℝ (Set.range (fun j => shot axis (tilt v) (P j))))
    (lo i) (hi i) a b unit
  suffices z : (mappedX v Q i+(α*u+β*d), Z v Q (α*s+β*t) (α*w+β*e) i) =
      α • (mappedX v U i+u,Z v U s w i) + β • (mappedX v V i+d,Z v V t e i) by
    rw [z];exact k
  apply Prod.ext
  · simp only [mappedX,Prod.fst_add,Prod.smul_fst,smul_eq_mul,avg i 1,avg i 2]
    ring
  · simp only [Z,mappedY,Prod.snd_add,Prod.smul_snd,smul_eq_mul,avg i 1,avg i 2,
      (line i).1,(line i).2]
    ring

def force (x : Cells.E) (i : Fin 8) (z : ℤ) : Cells.E :=
  Function.update x i ((z:ℝ)/1000000000000)

lemma on_face {C : Box} {x : Cells.E} (h : Cam.region C x) (i : Fin 8) (z : ℤ) :
    Cam.region (face C i z) (force x i z) := by
  intro j
  by_cases e : j = i
  · subst j
    simp only [face,force,Function.update_self]
    constructor <;> linarith
  simpa [face,force,e] using h j

lemma length_eq (x : Cells.E) {i : Fin 8} (p : transverse i) (z : ℤ) (j : Vertex) :
    geom (force x i z) j 0 = geom x j 0 := by
  fin_cases j <;> simp [geom,data,force,Ne.symm p.1,Ne.symm p.2.1,Ne.symm p.2.2]

lemma mix {C : Box} {x : Cells.E} (h : Cam.region C x) (i : Fin 8) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β=1 ∧
      ∀ j k, geom x j k =
        α*geom (force x i (C.lo i)) j k + β*geom (force x i (C.hi i)) j k := by
  obtain ⟨u,r,e⟩ := Cam.normalized (h i)
  let a := (1-u)/2
  let b := (1+u)/2
  have z : a+b=1 := by unfold a b;ring
  have m (l) : x l = a*force x i (C.lo i) l + b*force x i (C.hi i) l := by
    by_cases d : l=i
    · subst l
      simp only [force,Function.update_self,a,b]
      linarith only [e]
    simp only [force,Function.update_of_ne d,←add_mul,z,one_mul]
  rw [abs_le] at r
  refine ⟨a,b,by unfold a;linarith,by unfold b;linarith,z,?_⟩
  intro j k
  fin_cases j <;> fin_cases k <;> simp [geom,data,z] <;> exact m _

theorem deploy {B : Box} {P : Solid} {v : View} (p : Enclosed N B P)
    (k : valid B v) (n : v.k ≠ 0) {t : Sheet} {C : Box}
    (a : verify B v t C = true) {x : Cells.E} (r : Cam.region C x) :
    ∃ s u w, tiltFit v P (geom x) s u w := by
  induction t generalizing C x with
  | aim s w =>
    rw [verify,decide_eq_true_eq] at a
    obtain ⟨u,m⟩ := host_fit p k n (Cam.near_mem r) a
    exact ⟨s,u,w,m⟩
  | hinge i l h il ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨s,u,w,g⟩ := il a.1.2 (on_face r _ _)
    obtain ⟨t,d,e,f⟩ := ih a.2 (on_face r _ _)
    obtain ⟨α,β,A,D,E,M⟩ := mix r i
    exact ⟨_,_,_,blend g f A D E (fun j => ⟨length_eq x a.1.1 _ j,length_eq x a.1.1 _ j⟩) M⟩

theorem real_box {B : Box} {v : View} {t : Sheet} (h : ok B v t)
    {x : Cells.E} (u : Cam.region B x) : Witness (geom x) (R:ℝ) := by
  obtain ⟨s,d,w,f⟩ := deploy (Cam.near_mem u) h.2.1 h.2.2.1 h.2.2.2 u
  exact view (Cam.near_mem u) h.1 h.2.1 s d w f

theorem clear {B : Box} {v : View} {t : Sheet} (h : ok B v t)
    {x : Cells.E} (u : Cam.region B x) (f : Meter.Full (geom x)) :
    (R:ℝ) ≤ number (hull (geom x)) ∧
    passes (hull (geom x)) (Origin.scale+13000/1000000000000) := by
  have k := Five.lower f (by norm_num [R]) (real_box h u)
  have m : Origin.scale+13000/1000000000000 < (R:ℝ) := by
    norm_num [R];linarith only [Origin.scale_interval.2]
  exact ⟨k,Uniform.passes_below f (by linarith only [Origin.scale_interval.1]) (m.trans_le k)⟩

theorem grid_fit {B : Box} {v : View} {t : Sheet} (h : ok B v t)
    {q : Node} (u : InBox q B) : Witness (geom (grid N q)) (R:ℝ) := by
  apply real_box h
  intro i
  norm_num [grid,N]
  have a : (B.lo i:ℝ) ≤ q i := by exact_mod_cast (u i).1
  have b : (q i:ℝ) ≤ B.hi i := by exact_mod_cast (u i).2
  constructor <;> linarith only [a,b]

#print axioms deploy
#print axioms clear
#print axioms grid_fit
end Five.Lift10
