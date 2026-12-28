import PatternPerm
import Mathlib.Tactic.Ring
namespace Tetra
noncomputable section
namespace Orbit
set_option maxHeartbeats 3000000

def W (i j k l : I) (a b : ℝ) : I → Row :=
  ![![1,0,0,0],![0,1,0,0],edgeRow i j a,edgeRow k l b]

def Closed (i j k l : I) : Prop :=
  ∀ (u v : Row) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ¬grows (W i j k l a b) u v

theorem case_0103 (base : Closed 0 1 0 2) : Closed 0 1 0 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.refl _)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 1 0 3 a b (σ m) (τ n)) = W 0 1 0 2 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0112 (base : Closed 0 1 0 2) : Closed 0 1 1 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 1 1 2 a b (σ m) (τ n)) = W 0 1 0 2 (1-a) b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0113 (base : Closed 0 1 0 2) : Closed 0 1 1 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 1 1 3 a b (σ m) (τ n)) = W 0 1 0 2 (1-a) b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0201 (base : Closed 0 1 0 2) : Closed 0 2 0 1 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 2 0 1 a b (σ m) (τ n)) = W 0 1 0 2 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0301 (base : Closed 0 1 0 2) : Closed 0 3 0 1 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 0 1 a b (σ m) (τ n)) = W 0 1 0 2 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0302 (base : Closed 0 2 0 3) : Closed 0 3 0 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 0 2 a b (σ m) (τ n)) = W 0 2 0 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0303 (base : Closed 0 2 0 2) : Closed 0 3 0 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.refl _)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 0 3 a b (σ m) (τ n)) = W 0 2 0 2 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0312 (base : Closed 0 2 1 3) : Closed 0 3 1 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.refl _)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 1 2 a b (σ m) (τ n)) = W 0 2 1 3 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0313 (base : Closed 0 2 1 2) : Closed 0 3 1 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.refl _)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 1 3 a b (σ m) (τ n)) = W 0 2 1 2 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_0323 (base : Closed 0 2 2 3) : Closed 0 3 2 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.refl _)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 0 3 2 3 a b (σ m) (τ n)) = W 0 2 2 3 a (1-b) := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1201 (base : Closed 0 1 0 2) : Closed 1 2 0 1 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 0 1 a b (σ m) (τ n)) = W 0 1 0 2 (1-b) a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1202 (base : Closed 0 2 1 2) : Closed 1 2 0 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 0 2 a b (σ m) (τ n)) = W 0 2 1 2 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1203 (base : Closed 0 2 1 3) : Closed 1 2 0 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 0 3 a b (σ m) (τ n)) = W 0 2 1 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1212 (base : Closed 0 2 0 2) : Closed 1 2 1 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 1 2 a b (σ m) (τ n)) = W 0 2 0 2 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1213 (base : Closed 0 2 0 3) : Closed 1 2 1 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 1 3 a b (σ m) (τ n)) = W 0 2 0 3 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1223 (base : Closed 0 2 2 3) : Closed 1 2 2 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 2 2 3 a b (σ m) (τ n)) = W 0 2 2 3 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1301 (base : Closed 0 1 0 2) : Closed 1 3 0 1 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  let τ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 0 1 a b (σ m) (τ n)) = W 0 1 0 2 (1-b) a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1302 (base : Closed 0 2 1 3) : Closed 1 3 0 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 0 2 a b (σ m) (τ n)) = W 0 2 1 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1303 (base : Closed 0 2 1 2) : Closed 1 3 0 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 0 3 a b (σ m) (τ n)) = W 0 2 1 2 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1312 (base : Closed 0 2 0 3) : Closed 1 3 1 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 1 2 a b (σ m) (τ n)) = W 0 2 0 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1313 (base : Closed 0 2 0 2) : Closed 1 3 1 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 1 3 a b (σ m) (τ n)) = W 0 2 0 2 a b := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_1323 (base : Closed 0 2 2 3) : Closed 1 3 2 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 0 1)
  let τ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  have h := permute_grows g σ τ
  have eq : (fun m n => W 1 3 2 3 a b (σ m) (τ n)) = W 0 2 2 3 a (1-b) := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_2301 (base : Closed 0 1 2 3) : Closed 2 3 0 1 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 2 3 0 1 a b (σ m) (τ n)) = W 0 1 2 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_2302 (base : Closed 0 2 2 3) : Closed 2 3 0 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.refl _)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 2 3 0 2 a b (σ m) (τ n)) = W 0 2 2 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_2303 (base : Closed 0 2 2 3) : Closed 2 3 0 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := (Equiv.swap 2 3)
  let τ : Equiv.Perm I := (Equiv.swap 2 3)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 2 3 0 3 a b (σ m) (τ n)) = W 0 2 2 3 b (1-a) := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_2312 (base : Closed 0 2 2 3) : Closed 2 3 1 2 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  let τ : Equiv.Perm I := (Equiv.swap 0 1)
  have h := permute_grows g σ τ
  have eq : (fun m n => W 2 3 1 2 a b (σ m) (τ n)) = W 0 2 2 3 b a := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      rfl
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem case_2313 (base : Closed 0 2 2 3) : Closed 2 3 1 3 := by
  intro x y a b h0 h1 h2 h3 g
  let σ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  let τ : Equiv.Perm I := ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
  have h := permute_grows g σ τ
  have eq : (fun m n => W 2 3 1 3 a b (σ m) (τ n)) = W 0 2 2 3 b (1-a) := by
    funext m n
    fin_cases m <;> fin_cases n <;>
      first | rfl | norm_num [W,edgeRow,σ,τ,Equiv.swap_apply_def]
  rw [eq] at h
  exact base _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) h

theorem all_cases
    (c0101 : Closed 0 1 0 1)
    (c0102 : Closed 0 1 0 2)
    (c0123 : Closed 0 1 2 3)
    (c0202 : Closed 0 2 0 2)
    (c0203 : Closed 0 2 0 3)
    (c0212 : Closed 0 2 1 2)
    (c0213 : Closed 0 2 1 3)
    (c0223 : Closed 0 2 2 3)
    (c2323 : Closed 2 3 2 3)
    (i j k l : I) (ij : i < j) (kl : k < l) : Closed i j k l := by
  have edges : ∀ a b : I, a < b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide +kernel
  rcases edges i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals rcases edges k l kl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact c0101
  · exact c0102
  · exact case_0103 c0102
  · exact case_0112 c0102
  · exact case_0113 c0102
  · exact c0123
  · exact case_0201 c0102
  · exact c0202
  · exact c0203
  · exact c0212
  · exact c0213
  · exact c0223
  · exact case_0301 c0102
  · exact case_0302 c0203
  · exact case_0303 c0202
  · exact case_0312 c0213
  · exact case_0313 c0212
  · exact case_0323 c0223
  · exact case_1201 c0102
  · exact case_1202 c0212
  · exact case_1203 c0213
  · exact case_1212 c0202
  · exact case_1213 c0203
  · exact case_1223 c0223
  · exact case_1301 c0102
  · exact case_1302 c0213
  · exact case_1303 c0212
  · exact case_1312 c0203
  · exact case_1313 c0202
  · exact case_1323 c0223
  · exact case_2301 c0123
  · exact case_2302 c0223
  · exact case_2303 c0223
  · exact case_2312 c0223
  · exact case_2313 c0223
  · exact c2323
#print axioms all_cases
end Orbit
end
end Tetra
