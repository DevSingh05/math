import Shape13

/-! A two-dimensional result. The shorter pole height ranges from zero
through the conjectured minimizer, independently of the taller height. -/
noncomputable section
namespace Five.Shape13
open Tetra FourVertex Cells Box7 Real
open Nieuwland.Other.LowestNuTriangularBipyramid
open Five.Ana12 (A B T model)
open Five.LargerMetric (Nine Near)
set_option maxHeartbeats 6300000
set_option maxRecDepth 31000

theorem paid {v : Spec} {h b : ℝ} (q : valid v)
    (lo : v.lo ≤ h) (hi : h ≤ v.hi)
    (space : h+v.gap ≤ b) (top : b ≤ 1.26) :
    (v.price:ℝ) ≤ number (hull (body h b)) ∧
    Origin.scale < number (hull (body h b)) := by
  have bound : 1.00722384 ≤ (v.price:ℝ) := by
    have e := (Rat.cast_le (K:=ℝ)).mpr q.2.2.2.1
    norm_num at e ⊢;exact e
  have hp : 0 < h := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (show (1:ℝ) ≤ v.lo by exact_mod_cast q.1)) lo
  have f : Meter.Full (body h b) := Ana12.full (by norm_num) hp
  have g := Five.lower f (by linarith : 0 < (v.price:ℝ)) (projection q lo hi space top)
  exact ⟨g,by linarith only [g,bound,Origin.scale_interval.2]⟩

theorem gap {h b : ℝ} (lo : 1 ≤ h) (hi : h ≤ 1.25)
    (space : h+0.01 ≤ b) (top : b ≤ 1.26) :
    1.0073 ≤ number (hull (body h b)) := by
  simpa [first] using (paid first_ok (by norm_num [first];exact lo)
    (by norm_num [first] at hi ⊢;exact hi) (by norm_num [first] at space ⊢;exact space) top).1

private lemma read {h : ℝ} (l : 1.1175 ≤ h) (u : h ≤ 1.11774) :
    |6*(1+h^2)-(6+3*theta^2)| ≤ 0.002 := by
  obtain ⟨a,b⟩ := Origin.verified.height
  rw [abs_le]
  constructor <;> nlinarith only [a,b,l,u]

lemma center {h b : ℝ} (l : 1.1175 ≤ h) (ord : h ≤ b) (u : b ≤ 1.11774) :
    rigid (body h b) := by
  let Q := fun i => Real.sqrt 6 • body h b i
  have rp : 0 < Real.sqrt 6 := by positivity
  have eq : number (hull Q) = number (hull (body h b)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (body h b)
  have z (i j : Vertex) : dist (Q i) (Q j)^2=6*dist (body h b i) (body h b j)^2 := by
    simp only [Q,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have m : Nine Q theta := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (intro i; fin_cases i)
    all_goals
      rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [body,model,A,B,Ana12.C,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [abs_le.mp (read l (ord.trans u)),
        abs_le.mp (read (l.trans ord) u),Ana12.t_sq]
  refine ⟨(Passage5.distance_nine _ m).1.trans_eq eq,fun r => ?_⟩
  exact Box7.pull _ _ rp (AffineIsometryEquiv.refl ℝ Space) (Equiv.refl Vertex)
    (Passage5.metric_nine _ m (eq.trans_le r)).1

lemma small {h b : ℝ} (ph : 0<h) (ord : h ≤ b) (lo : h ≤ 1.0595)
    (top : b ≤ 1.26) : Origin.scale < number (hull (body h b)) := by
  have t : 2509/2491 ≤ number (hull (body h b)) :=
    (Ana12.asymmetric (e:=1) (x:=0) (y:=0) (u:=0) (v:=0) (r:=0) (t:=0)
      (by norm_num) ph (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)).2.1
  linarith only [t,Origin.scale_interval.2]

lemma trivial_rigid {P : Solid} (z : Origin.scale < number (hull P)) : rigid P :=
  ⟨z.le,fun k => False.elim (z.not_ge k)⟩

theorem range {h b : ℝ} (ph : 0<h) (ord : h ≤ b)
    (hi : h ≤ 1.11773) (top : b ≤ 1.26) :
    rigid (body h b) := by
  rcases le_or_gt 1.1175 h with l|l
  · rcases le_or_gt b 1.11774 with u|u
    · exact center l ord u
    have g := (paid fifth_ok (h:=h) (by norm_num [fifth];linarith)
      (by norm_num [fifth];linarith) (by norm_num [fifth];linarith) top).2
    exact trivial_rigid g
  rcases le_or_gt 1.095 h with t|t
  · exact trivial_rigid (paid middle_ok (h:=h) (by norm_num [middle];linarith)
      (by norm_num [middle];linarith) (by norm_num [middle];linarith) top).2
  rcases le_or_gt 1.0595 h with z|z
  · exact trivial_rigid (paid early_ok (h:=h) (by norm_num [early];linarith)
      (by norm_num [early];linarith) (by norm_num [early];linarith) top).2
  exact trivial_rigid (small ph ord z.le top)
#print axioms range
#print axioms gap
end Five.Shape13
