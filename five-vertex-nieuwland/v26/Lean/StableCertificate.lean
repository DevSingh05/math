import StableWeights
/-! Check a robust obstruction using a finite list of directions.
Each encoded constraint keeps both components of the translation
and the lower endpoint of the permitted interval. -/
noncomputable section
namespace Five.StableWeights
open Tetra FourVertex Real Tetra.Expansion Eliminate24
open Chord15 (base)
open Seven24 (eval3)
set_option maxHeartbeats 4100000
set_option maxRecDepth 31000

structure Cut where
  n : Plane
  i : Vertex
  a : ℝ
  h : ℝ

def valid (P : Solid) (A B : Space) (c : Cut) :=
  (∀ j∈base,Center23.shadow P A B c.n j≤c.a) ∧
    Center23.shadow P A B c.n 3≤c.h ∧ Center23.shadow P A B c.n 4≤c.h

def encode (P : Solid) (C D : Space) (s b ε : ℝ) (c : Cut) : ℝ × ℝ × ℝ × ℝ :=
  (c.n.1,c.n.2,c.a-c.h,s*Center23.shadow P C D c.n c.i+min 0 (c.a-c.h)*b
    -c.a-(1+s)*radius c.n ε)

def allRows (P : Solid) (C D : Space) (s b ε : ℝ) (G : List Cut) :=
  [(0,0,-1,0),(0,0,1,b-1)] ++ G.map (encode P C D s b ε)

def obstruction (P : Solid) (C D : Space) (s b ε : ℝ) (G : List Cut) :=
  ∃ r ∈ Eliminate24.drop (Eliminate24.drop (Eliminate24.drop (allRows P C D s b ε G))), 0<r

variable {P Q : Solid} {A B C D : Space} {s b ε R : ℝ} {t : Plane} {G : List Cut}

theorem excluded (allowed : ∀ c∈G, valid P A B c)
    (cert : obstruction P C D s b ε G) :
    ∀ L,0≤L → L+b≤1 → ∀ y, ¬necessary P A B C D s b ε L y := by
  rintro L lo hi ⟨x,y⟩ f
  let I : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  have d : check I (Eliminate24.drop (Eliminate24.drop
      (Eliminate24.drop (allRows P C D s b ε G)))) := by
    rw [project]
    refine ⟨L,?_⟩
    rw [project]
    refine ⟨y,?_⟩
    rw [project]
    refine ⟨x,?_⟩
    change check (eval3 x y L) _
    intro q h
    simp only [allRows,List.mem_append,List.mem_cons,List.mem_map] at h
    rcases h with (rfl|rfl|e)|⟨c,u,rfl⟩
    · simpa using lo
    · simp;linarith
    · simp at e
    obtain ⟨v,w,z⟩ := allowed c u
    have e := f c.n c.a c.h c.i v w z
    simp only [Panel13.pay] at e
    simp only [encode,Seven24.val3,Seven24.val2]
    linarith only [e]
  obtain ⟨r,k,w⟩ := cert
  exact (not_le_of_gt w) (d r k)

theorem certify (ab : Ortho2 A B) (cd : Ortho2 C D) (ps : 0<s) (pe : 0<ε)
    (gap : (1+s)*ε<R) (near : ∀ i, ‖Q i-P i‖≤ε)
    (good : ∀ i, ∀ x y : ℝ, (x= -R ∨ x=R) → (y= -R ∨ y=R) →
      s • shot C D (P i)+t+(x,y)∈panel P A B)
    (allowed : ∀ c∈G, valid P A B c) (cert : obstruction P C D s b ε G) :
    (∀ i, s • shot C D (Q i)+t∈interior (panel Q A B)) ∧
      ¬restricted Q A B C D s b := by
  refine robust ab cd ps pe gap near ?_ (excluded allowed cert)
  have h := lt_trans (mul_pos (add_pos zero_lt_one ps) pe) gap
  exact fun i => Halo.square (convex_convexHull ℝ _) h _ (good i)

#print axioms excluded
#print axioms certify
end Five.StableWeights
