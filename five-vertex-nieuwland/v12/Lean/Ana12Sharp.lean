import Ana12Near

/-! Stress test. For a centered symmetric input, the specified camera
pair has an exact maximum pole height, even if translated freely. -/
noncomputable section
namespace Five.Ana12
open Tetra FourVertex
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

def centered (h : ℝ) := model 1 0 0 h 0 0 h

def image (h : ℝ) (i : Vertex) :=
  let z := centered h i
  mark (z 0) (z 1) (z 2)

def held (h : ℝ) : Prop :=
  ∃ t : Plane, ∀ i, image h i+t ∈ wall (centered h) 1 0

theorem identify (h : ℝ) (i : Vertex) :
    image h i = S • shot (left (E 1 0) (F 1 0) (G 1)) (up (F 1 0) (G 1)) (centered h i)+delta := by
  rw [pose]
  simp [image,shot,Shadow9.dot,E,F,G]

theorem accepts {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 94977919/89640000) : held h := by
  refine ⟨0,?_⟩
  have f : a0 ∈ wall (centered h) 1 0 ∧ a1 ∈ wall (centered h) 1 0 ∧ a2 ∈ wall (centered h) 1 0 := by
    have good (i : Vertex) : ((centered h i 0,centered h i 1):Plane) ∈ wall (centered h) 1 0 := by
      simpa [shot,E,F,Shadow9.dot,wall] using Five.corner (P:=centered h) (a:=E 1 0) (b:=F 1 0) i
    exact ⟨good 0,good 1,good 2⟩
  intro i
  rw [add_zero]
  apply panel_mem f
  fin_cases i
  · exact equator (t:=a0) (Or.inl rfl)
  · exact equator (t:=a1) (Or.inr (Or.inl rfl))
  · exact equator (t:=a2) (Or.inr (Or.inr rfl))
  · change admissible 0 0 (-1*h)
    rw [neg_one_mul]
    obtain ⟨_,a,_,b,r,_,t,_⟩ := bounds
    apply project (by norm_num : (0:ℝ)≤0) (by norm_num)
    · norm_num [Y,L,M,S,s,c]
      linarith only [hi]
    · linarith only [a,mul_nonneg r lo]
    linarith only [b,mul_nonneg t lo]
  change admissible 0 0 (1*h)
  rw [one_mul]
  apply above (by norm_num : (0:ℝ)≤0) (by norm_num) (by norm_num) lo <;> linarith only [hi]

def eval (a b : ℝ) (x : Plane) := a*x.1+b*x.2

lemma support {h a b u : ℝ} {x : Plane}
    (base : eval a b a0 ≤ u ∧ eval a b a1 ≤ u ∧ eval a b a2 ≤ u ∧ 0 ≤ u)
    (m : x ∈ wall (centered h) 1 0) : eval a b x ≤ u := by
  have c0 : Convex ℝ {p : Plane | eval a b p ≤ u} := by
    intro p hp q hq r s hr hs eqn
    change eval a b p ≤ _ at hp
    change eval a b q ≤ _ at hq
    change eval a b _ ≤ _
    calc
      _ = r*eval a b p+s*eval a b q := by
        simp only [eval,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul];ring
      _ ≤ r*u+s*u := add_le_add (mul_le_mul_of_nonneg_left hp hr) (mul_le_mul_of_nonneg_left hq hs)
      _ = _ := by rw [←add_mul,eqn,one_mul]
  have g (i : Vertex) : eval a b (shot (E 1 0) (F 1 0) (centered h i)) ≤ u := by
    have k : shot (E 1 0) (F 1 0) (centered h i) = (centered h i 0,centered h i 1) := by
      simp [shot,E,F,Shadow9.dot]
    rw [k]
    fin_cases i
    · exact base.1
    · exact base.2.1
    · exact base.2.2.1
    · simpa [eval,model,centered] using base.2.2.2
    simpa [eval,model,centered] using base.2.2.2
  exact convexHull_min (Set.range_subset_iff.mpr g) c0 m

lemma restrict {h : ℝ} (ok : held h) : h ≤ 94977919/89640000 := by
  obtain ⟨t,f⟩ := ok
  have l := support (a:=-T) (b:=1) (u:=1)
    (by simp [eval,a0,a1,a2];split_ands <;> nlinarith only [t_sq]) (f 0)
  have r := support (a:=T) (b:=1) (u:=1)
    (by simp [eval,a0,a1,a2];split_ands <;> nlinarith only [t_sq]) (f 1)
  have m := support (a:=0) (b:=-1) (u:=1/2)
    (by norm_num [eval,a0,a1,a2]) (f 3)
  norm_num [eval,image,centered,model,A,B,mark,X,Y,L,M,S,c,s] at l r m
  linarith only [l,r,m,t_sq]

theorem fixed_iff (h : ℝ) (lo : 0≤h) : held h ↔ h ≤ 94977919/89640000 :=
  ⟨restrict,accepts lo⟩

#print axioms fixed_iff
#print axioms identify
end Five.Ana12
