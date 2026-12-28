import TightBox
noncomputable section
namespace Five.TightBox
open Tetra FourVertex Meter Five.Uniform Filter Topology Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def inserted : Solid := Fin.cons (0:Space) Tetra.Sanity.regular

theorem inserted_info : Full inserted ∧ Function.Injective inserted ∧ number (hull inserted) = goal := by
  have x : Set.range inserted = insert 0 (Set.range Tetra.Sanity.regular) := by
    ext p
    simp [inserted,Fin.exists_fin_succ]
  have mem : (0:Space) ∈ body Tetra.Sanity.regular := by
    have b : Bary (fun _ => 1/4) := by
      exact ⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_four]⟩
    have e : (∑ i : I, (1/4:ℝ) • Tetra.Sanity.regular i) = 0 := by
      ext j;fin_cases j <;> norm_num [Tetra.Sanity.regular,Fin.sum_univ_four]
    rw [← e]
    exact PassageFive.contains b
  have eq : hull inserted = body Tetra.Sanity.regular := by
    rw [hull,x]
    exact Set.Subset.antisymm
      (convexHull_min (Set.insert_subset mem (subset_convexHull ℝ _)) (convex_convexHull ℝ _))
      (convexHull_mono (Set.subset_insert _ _))
  unfold Full
  rw [eq]
  refine ⟨interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (Tetra.full Tetra.Sanity.regular_independent),?_,(FourVertex.number_eq _).trans Tetra.minimum_attained⟩
  have ne (i : I) : Tetra.Sanity.regular i ≠ 0 := by
    intro j
    have u := congrArg (fun v : Space => v 0) j
    fin_cases i <;> norm_num [Tetra.Sanity.regular] at u
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · intro; rfl
  · intro e; exact False.elim (ne _ e.symm)
  · intro e; exact False.elim (ne _ e)
  · intro e;exact congrArg Fin.succ (Tetra.Sanity.regular_independent.injective e)

theorem gap : goal < 1.0147 := by
  have l : √3 < (1.73206:ℝ) := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have u : (2.44948:ℝ) < √6 := by
    nlinarith [sqrt_nonneg 6,sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  unfold goal;linarith

theorem lsc : LowerSemicontinuousOn value domain := by
  intro p hp s lt
  have ne : {r | passes (hull (sample p)) r}.Nonempty := ⟨1, Open.unit (genuine hp)⟩
  obtain ⟨r,hr,a⟩ := exists_lt_of_lt_csSup ne lt
  have o : IsOpen {p | passes (hull (sample p)) r} :=
    Open.open_fits.preimage (continuous_sample.prodMk continuous_const)
  have near : ∀ᶠ q in 𝓝[domain] p, passes (hull (sample q)) r :=
    mem_nhdsWithin_of_mem_nhds (o.mem_nhds hr)
  filter_upwards [near,self_mem_nhdsWithin] with q b e
  exact lt_of_lt_of_le a (le_csSup (bdd (P:=sample q) (genuine e)) b)

theorem attained :
    ∃ p ∈ domain, 1 < value p ∧ value p ≤ goal ∧
      ∀ P : Solid, Full P → value p ≤ number (hull P) := by
  obtain ⟨h,_,k⟩ := inserted_info
  obtain ⟨X,Y,Z,g,e⟩ := confine h (k.trans_lt gap)
  obtain ⟨p,hp,l⟩ := lsc.exists_isMinOn ⟨_,g⟩ compact
  have a : value p ≤ goal := (show value p ≤ value (X,Y,Z) from l g).trans_eq (e.trans k)
  refine ⟨p,hp,Uniform.above_one _ (genuine hp),a,?_⟩
  intro P hP
  rcases lt_or_ge (number (hull P)) 1.0147 with lo|hi
  · obtain ⟨x,y,z,d,w⟩ := confine hP lo
    exact le_trans (l d) w.le
  · exact a.trans (gap.le.trans hi)
#print axioms attained
end Five.TightBox
