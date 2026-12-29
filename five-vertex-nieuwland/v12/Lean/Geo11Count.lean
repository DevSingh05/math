import Geo11Dense
/-! A strictly blocked direction can be assigned to an eligible
triple, simultaneously in all eight probes. -/
noncomputable section
namespace Five.Geo11
open Rod Rod.Triple Rod.Seven Set Filter Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

def regular (X : Data) (u v : ℝ) (p : Pair) :=
  ∀ (i : Index) (n m : Fin 10), n ≠ m →
    |F X (U u v i) (V u v i) p n| ≠ |F X (U u v i) (V u v i) p m|

lemma generic {X : Data} (mono : StrictMono X) {u v : ℝ} (g : u^2+v^2=1) :
    Dense {p | regular X u v p} := by
  let W := fun (i : Index) (n m : Fin 10) =>
    {p | n ≠ m → |F X (U u v i) (V u v i) p n| ≠ |F X (U u v i) (V u v i) p m|}
  have o (i n m) : IsOpen (W i n m) := by
    by_cases h : n = m
    · simp [W,h]
    simp only [W,Ne, h,not_false_eq_true,true_implies]
    exact isOpen_ne_fun (continuous_F _ _ _ _).abs (continuous_F _ _ _ _).abs
  have r (i n m) : Dense (W i n m) := by
    by_cases h : n = m
    · simp [W,h]
    simp only [W,Ne, h,not_false_eq_true,true_implies]
    exact separate_dense mono (rot g i) h
  have e : {p | regular X u v p} = ⋂ i, ⋂ n, ⋂ m, W i n m := by
    ext p; simp [regular,W]
  rw [e]
  apply dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite (fun n =>
    isOpen_iInter_of_finite (o i n)))
  intro i
  exact dense_iInter_of_isOpen (fun n => isOpen_iInter_of_finite (o i n))
    (fun n => dense_iInter_of_isOpen (o i n) (r i n))

lemma orthogonal {r : Data} {p : Pair} (a b : ℝ)
    (h : cancels r p.1) (k : cancels r p.2) : cancels r (Dot a b p) := by
  unfold cancels at *
  rw [Fin.sum_univ_five] at h k ⊢
  unfold Dot
  linear_combination a*h+b*k

theorem narrow {X : Data} (mono : StrictMono X) {u v : ℝ} (g : u^2+v^2=1)
    {p : Pair} {D : ℝ} (pos : 0<D)
    (disk : ∀ n, coeff X p.1 n ^2+coeff X p.2 n ^2 ≤ D^2) :
    ∃ i, ∀ n, |F X (U u v i) (V u v i) p n| ≤ price i*D := by
  by_contra! no
  choose k big using no
  let score := fun i q n => |F X (U u v i) (V u v i) q n|
  have co (i n) : Continuous (fun q => score i q n) := (continuous_F _ _ _ _).abs
  let S := {q : Pair | ∀ i n, score i p n ≤ price i*D → score i q n < score i q (k i)}
  have o : IsOpen S := by
    simp only [S,Set.ofPred_forall]
    apply isOpen_iInter_of_finite;intro i
    apply isOpen_iInter_of_finite;intro n
    apply isOpen_iInter_of_finite;intro _
    exact isOpen_lt (co i n) (co i (k i))
  have hp : p∈S := fun i n m => m.trans_lt (big i)
  obtain ⟨q,t,r⟩ := (generic mono g).exists_mem_open o ⟨p,hp⟩
  choose j _ best using fun i => Finset.exists_max_image Finset.univ (score i q) Finset.univ_nonempty
  have strong (i) : price i*D < score i p (j i) :=
    lt_of_not_ge (fun m => (best i (k i) (Finset.mem_univ _)).not_gt (r i _ m))
  have inj : Function.Injective j := by
    intro i l z
    have x := strong i
    rw [z] at x
    apply lock g pos (disk (j l)) (i:=i) (j:=l)
    · rwa [←linear X _ _ p]
    · rw [←linear X _ _ p];exact strong l
  obtain ⟨w,h,c,d⟩ := relation X q.1 q.2
  have active (i) : potential w (j i) = true := by
    apply eligible h (orthogonal (U u v i) (V u v i) c d) mono
    have z (m : Fin 10) (ne : m≠j i) : score i q m < score i q (j i) :=
      lt_of_le_of_ne (best i m (Finset.mem_univ _)) (t i m (j i) ne)
    obtain ⟨m,ne⟩ := exists_ne (j i)
    exact ⟨lt_of_le_of_lt (abs_nonneg _) (z m ne),z⟩
  have sub : Finset.univ.image j ⊆ (Finset.univ.filter fun n => potential w n = true) := by
    intro x y
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,active i⟩
  have e := (Finset.card_le_card sub).trans (few h mono)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at e
  exact (by decide : ¬(8:ℕ) ≤ 7) e

#print axioms narrow
end Five.Geo11
