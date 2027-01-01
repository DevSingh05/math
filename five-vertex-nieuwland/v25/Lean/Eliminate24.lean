import Passage23
/-! Exact projection of finite systems. A row (a,r) stands for
a*x + F(r) ≤ 0. No division in the output. -/
noncomputable section
namespace Five.Eliminate24
open Real
set_option maxHeartbeats 3300000
variable {A : Type} [AddCommGroup A] [Module ℝ A]

def check (F : A →ₗ[ℝ] ℝ) (L : List A) := ∀ r ∈ L, F r ≤ 0

def push (x : ℝ) (F : A →ₗ[ℝ] ℝ) : ℝ × A →ₗ[ℝ] ℝ :=
  x • LinearMap.fst ℝ ℝ A + F.comp (LinearMap.snd ℝ ℝ A)

@[simp] lemma value (x : ℝ) (F : A →ₗ[ℝ] ℝ) (r : ℝ × A) :
    push x F r = x*r.1 + F r.2 := rfl

def pairs (L : List (ℝ × A)) :=
  (L.filter fun u => decide (u.1 < 0)).flatMap fun u =>
    (L.filter fun v => decide (0 < v.1)).map fun v =>
      v.1 • u.2 - u.1 • v.2

def drop (L : List (ℝ × A)) :=
  (L.filter fun u => decide (u.1 = 0)).map Prod.snd ++ pairs L

lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x≤y) :
    ∃ z, (∀ x ∈ s, x≤z) ∧ (∀ y ∈ t,z≤y) := by
  by_cases b : s.Nonempty
  · exact ⟨s.max' b,fun _ i => Finset.le_max' _ _ i,h _ (Finset.max'_mem s b)⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp b]
  by_cases c : t.Nonempty
  · exact ⟨t.min' c,by simp,fun _ i => Finset.min'_le _ _ i⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp c]
  exact ⟨0,by simp⟩

theorem project (F : A →ₗ[ℝ] ℝ) (L : List (ℝ × A)) :
    check F (drop L) ↔ ∃ x, check (push x F) L := by
  classical
  let lim := fun u : ℝ × A => -F u.2/u.1
  constructor
  · intro g
    have cross (u v : ℝ × A) (i : u∈L) (j : v∈L) (p : u.1<0) (q : 0<v.1) :
        lim u ≤ lim v := by
      have e : v.1 • u.2-u.1 • v.2 ∈ pairs L := by
        apply List.mem_flatMap.mpr
        refine ⟨u,by simp [i,p],?_⟩
        exact List.mem_map.mpr ⟨v,by simp [j,q],rfl⟩
      have k := g _ (List.mem_append_right _ e)
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at k
      unfold lim
      rw [div_le_iff_of_neg p,div_mul_eq_mul_div,div_le_iff₀ q]
      linarith only [k]
    let B := fun f : ℝ × A → Bool => ((L.filter f).map lim).toFinset
    obtain ⟨z,a,b⟩ := between (B fun u => decide (u.1 < 0)) (B fun u => decide (0 < u.1))
      (by
        simp only [B,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
        rintro _ ⟨u,⟨i,p⟩,rfl⟩ _ ⟨v,⟨j,q⟩,rfl⟩
        exact cross u v i j p q)
    refine ⟨z,fun u h => ?_⟩
    rw [value]
    rcases lt_trichotomy u.1 0 with p|p|p
    · have d := a (lim u) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,by simp [h,p],rfl⟩))
      linarith only [(div_le_iff_of_neg p).mp d]
    · rw [p,mul_zero,zero_add]
      exact g _ (List.mem_append_left _ (List.mem_map.mpr ⟨u,by simp [h,p],rfl⟩))
    have d := b (lim u) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,by simp [h,p],rfl⟩))
    linarith only [(le_div_iff₀ p).mp d]
  rintro ⟨x,g⟩ r e
  simp only [drop,pairs,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
    decide_eq_true_eq] at e
  rcases e with ⟨u,⟨i,p⟩,rfl⟩|⟨u,⟨i,p⟩,v,⟨j,q⟩,rfl⟩
  · simpa only [value,p,mul_zero,zero_add] using g u i
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have l := mul_nonpos_of_nonneg_of_nonpos q.le (g u i)
  have k := mul_nonneg_of_nonpos_of_nonpos p.le (g v j)
  rw [value] at l k
  linarith only [l,k]
#print axioms project
end Five.Eliminate24
