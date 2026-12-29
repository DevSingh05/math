import Twin11Cover
/-! Upgrade the frozen-orientation failure to unit scale when the
balanced sum of moving supports exceeds that of the host. -/
namespace Five.Twin11
open Tetra Cam Cam.Frozen
set_option maxHeartbeats 3900000
set_option maxRecDepth 32000

def stronger (f : Case) :=
  let q := f.point
  let d := f.cert
  let a := freeze f.trial.policy.host
  let b := freeze f.trial.policy.plug
  den b * total q a d.w d.top < den a * total q b d.w d.bottom
instance (f : Case) : Decidable (stronger f) := by unfold stronger;dsimp only;infer_instance

noncomputable section
private theorem unit_failure {q : Tuple} {a b : Q ℤ} {d : Cert} (h : Frozen.checked q a b d)
    (gap : den b * total q a d.w d.top < den a * total q b d.w d.bottom)
    {s : ℝ} (big : 1 ≤ s) (t : Plane) :
    ¬ ∀ i, s • view (lift b) (shape q i) + t ∈
      convexHull ℝ (Set.range (fun j => view (lift a) (shape q j))) := by
  intro all
  obtain ⟨pa,pb,e,f,m,p,_⟩ := h
  have ua : 0 < den (lift a) := by rw [←den_cast];exact_mod_cast pa
  have ub : 0 < den (lift b) := by rw [←den_cast];exact_mod_cast pb
  have m' (i : Index) (j : Vertex) :
      eval (d.w i) (view (lift a) (shape q j)) ≤
        eval (d.w i) (view (lift a) (shape q (d.top i))) := by
    have g := (Int.cast_le (R:=ℝ)).mpr (m i j)
    rw [score_cast _ _ pa,score_cast _ _ pa] at g
    exact le_of_mul_le_mul_left g (by positivity)
  have bounds (j : Index) :
      s*eval (d.w j) (view (lift b) (shape q (d.bottom j))) + eval (d.w j) t ≤
        eval (d.w j) (view (lift a) (shape q (d.top j))) := by
    rw [←eval_add]
    exact support (Y:=fun i => view (lift a) (shape q i)) (m' j) (all _)
  have hi : s * sumVal q b d.w d.bottom ≤ sumVal q a d.w d.top := by
    dsimp only [sumVal]
    linarith only [bounds 0,bounds 1,bounds 2,zero _ e f t]
  have lo := (Int.cast_lt (R:=ℝ)).mpr gap
  simp only [Int.cast_mul,total_cast _ a pa,total_cast _ b pb,den_cast] at lo
  have less : sumVal q a d.w d.top < sumVal q b d.w d.bottom := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1000000000000:ℝ)*den (lift a)*den (lift b) by positivity)
    linarith only [lo]
  have pos : (0:ℝ) < sumVal q b d.w d.bottom := by
    have g := (Int.cast_pos (R:=ℝ)).mpr p
    rw [total_cast _ _ pb] at g
    exact pos_of_mul_pos_right g (by positivity)
  linarith only [less,hi,mul_le_mul_of_nonneg_right big pos.le]

def strongerContrast (f : Case) : Prop :=
  Camera10.contrast f ∧ ∀ s : ℝ, 1 ≤ s → ¬frozenFit f.trial.policy (shape f.point) s

lemma lower_cut {f : Case} (h : Camera10.check f) (g : stronger f) : strongerContrast f := by
  refine ⟨Camera10.negative h,?_⟩
  rintro s big ⟨t,a⟩
  rw [at_zero,at_zero] at a
  exact unit_failure h.2.2 g big t a
#print axioms lower_cut
end
end Five.Twin11
