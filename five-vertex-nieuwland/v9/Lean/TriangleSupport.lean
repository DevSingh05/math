import FiniteFive
/-! Eliminate the continuous translation variable by three support values.
The triangle may be any triangle inside the host shadow. -/
noncomputable section
namespace Five.Support8
open Tetra Tetra.Expansion FourVertex
set_option maxRecDepth 19000
set_option maxHeartbeats 3200000

def test (A B C : Plane) (Y : Vertex → Plane) : Prop :=
  ∀ i j k, 0 ≤ area B C (Y i) + area C A (Y j) + area A B (Y k)

lemma total (A B C x : Plane) :
    area B C x + area C A x + area A B x = area A B C := by
  unfold area;ring

def place (A B C : Plane) (b c : ℝ) : Plane :=
  (area A B C)⁻¹ • (b • (A-B)+c • (A-C))

lemma offset (A B C z : Plane) (pos : 0 < area A B C) (b c : ℝ) :
    area C A (z + place A B C b c) = area C A z - b ∧
    area A B (z + place A B C b c) = area A B z - c := by
  have nz := pos.ne'
  unfold place
  unfold area at nz ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
  constructor <;> field_simp <;> ring

theorem translation {A B C : Plane} {Y : Vertex → Plane} (pos : 0 < area A B C) :
    test A B C Y ↔ ∃ t : Plane, ∀ i, 0 ≤ area B C (Y i+t) ∧
      0 ≤ area C A (Y i+t) ∧ 0 ≤ area A B (Y i+t) := by
  constructor
  · intro m
    obtain ⟨j,_,hb⟩ := Finset.exists_min_image Finset.univ
      (fun i => area C A (Y i)) Finset.univ_nonempty
    obtain ⟨k,_,hc⟩ := Finset.exists_min_image Finset.univ
      (fun i => area A B (Y i)) Finset.univ_nonempty
    let t := place A B C (area C A (Y j)) (area A B (Y k))
    refine ⟨t, fun i => ?_⟩
    have ob : area C A (Y i+t) = area C A (Y i)-area C A (Y j) :=
      (offset _ _ _ _ pos _ _).1
    have oc : area A B (Y i+t) = area A B (Y i)-area A B (Y k) :=
      (offset _ _ _ _ pos _ _).2
    refine ⟨?_,by rw [ob]; exact sub_nonneg.mpr (hb i (Finset.mem_univ _)),
      by rw [oc];exact sub_nonneg.mpr (hc i (Finset.mem_univ _))⟩
    linarith only [total A B C (Y i),total A B C (Y i+t),ob,oc,m i j k]
  · rintro ⟨t,m⟩ i j k
    have u := add_nonneg (add_nonneg (m i).1 (m j).2.1) (m k).2.2
    have g : area B C (Y i+t)+area C A (Y j+t)+area A B (Y k+t) =
        area B C (Y i)+area C A (Y j)+area A B (Y k) := by
      simp only [area,Prod.fst_add,Prod.snd_add];ring
    rw [←g];exact u

theorem give {P : Solid} {a b c d : Space} {s : ℝ} {A B C : Plane}
    (host : Ortho2 a b) (plug : Ortho2 c d)
    (oa : A ∈ panel P a b) (ob : B ∈ panel P a b) (oc : C ∈ panel P a b)
    (pos : 0 < area A B C) (m : test A B C (fun i => s • shot c d (P i))) : Witness P s := by
  obtain ⟨t,k⟩ := (translation pos).mp m
  exact ⟨a,b,c,d,t,host,plug,fun i => triangle (convex_convexHull ℝ _) _ _ _
    oa ob oc _ pos (k i).2.2 (k i).1 (k i).2.1⟩
#print axioms translation
#print axioms give
end Five.Support8
