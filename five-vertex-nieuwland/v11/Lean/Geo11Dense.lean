import Geo11Rays
/-! Ties among exposed triples are removed simultaneously in all
probe directions, while preserving every strict winner comparison. -/
noncomputable section
namespace Five.Geo11
open Rod Rod.Triple Rod.Seven Set Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
abbrev Pair := Data × Data

def Dot (d e : ℝ) (p : Pair) : Data := fun i => d*p.1 i + e*p.2 i
def F (X : Data) (d e : ℝ) (p : Pair) (n : Fin 10) := coeff X (Dot d e p) n
lemma linear (X : Data) (d e : ℝ) (p : Pair) (n : Fin 10) :
    F X d e p n = d*coeff X p.1 n+e*coeff X p.2 n := by
  unfold F Dot coeff value num;ring

lemma continuous_F (X : Data) (d e : ℝ) (n : Fin 10) : Continuous (fun p => F X d e p n) := by
  unfold F Dot coeff value num
  apply Continuous.div_const
  fun_prop

lemma diff (X : Data) (d e : ℝ) (p v : Pair) (t : ℝ) (n : Fin 10) :
    F X d e (p+t • v) n=F X d e p n+t*F X d e v n := by
  simp only [F,Dot,coeff,value,num,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma distinct_index : ∀ n m : Fin 10, n ≠ m → ∃ i : Vertex,
    (i=(labels n).1 ∨ i=(labels n).2.1 ∨ i=(labels n).2.2) ∧
    i≠(labels m).1 ∧ i≠(labels m).2.1 ∧ i≠(labels m).2.2 := by decide +kernel

lemma isolate {X : Data} (h : StrictMono X) {d e : ℝ} (w : d^2+e^2=1)
    {n m : Fin 10} (q : n≠m) : ∃ p : Pair, F X d e p n ≠ 0 ∧ F X d e p m = 0 := by
  obtain ⟨i,a,b,c,g⟩ := distinct_index n m q
  let W : Data := fun j => if i=j then 1 else 0
  let p : Pair := (d • W,e • W)
  have f : Dot d e p = W := by
    funext j
    simp only [Dot,p,Pi.smul_apply,smul_eq_mul]
    linear_combination W j*w
  refine ⟨p,?_,?_⟩
  · obtain ⟨u,v,_⟩ := order_all n
    have l := h u
    have r := h v
    rw [F,f,coeff,value,span l.le r.le]
    apply div_ne_zero _ (sub_pos.mpr (l.trans r)).ne'
    rcases a with a|a|a
    all_goals simp [num,W,a,u.ne,v.ne,(u.trans v).ne,Ne.symm u.ne,Ne.symm v.ne,Ne.symm (u.trans v).ne]
    all_goals linarith
  rw [F,f]
  simp [coeff,value,num,W,b,c,g]

lemma dense_linear {f : Pair → ℝ}
    (g : ∀ p v : Pair, ∀ t : ℝ, f (p+t • v)=f p+t*f v)
    (w : ∃ v, f v ≠ 0) : Dense {p | f p ≠ 0} := by
  obtain ⟨v,h⟩ := w
  apply dense_iff_inter_open.mpr
  intro U o y
  obtain ⟨p,hp⟩ := y
  by_cases z : f p=0
  · have cont : Continuous (fun t : ℝ => p+t • v) := by fun_prop
    obtain ⟨r,a,b⟩ := Metric.isOpen_iff.mp (o.preimage cont) 0 (by simpa using hp)
    have k : 0 < r/2 := by positivity
    have m := b (show r/2 ∈ Metric.ball (0:ℝ) r by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos k];linarith)
    exact ⟨p+(r/2) • v,m,by rw [Set.mem_ofPred_eq,g,z,zero_add];exact mul_ne_zero k.ne' h⟩
  exact ⟨p,hp,z⟩

lemma separate_dense {X : Data} (h : StrictMono X) {d e : ℝ} (w : d^2+e^2=1)
    {n m : Fin 10} (q : n≠m) : Dense {p | |F X d e p n| ≠ |F X d e p m|} := by
  obtain ⟨v,k,l⟩ := isolate h w q
  have a : Dense {p | F X d e p n - F X d e p m ≠ 0} := by
    apply dense_linear _ ⟨v,by simpa [l] using k⟩
    intro p t r;rw [diff,diff];ring
  have b : Dense {p | F X d e p n + F X d e p m ≠ 0} := by
    apply dense_linear _ ⟨v,by simpa [l] using k⟩
    intro p t r;rw [diff,diff];ring
  apply (a.inter_of_isOpen_right b (isOpen_ne_fun
    ((continuous_F _ _ _ _).add (continuous_F _ _ _ _)) continuous_const)).mono
  intro p hp z
  rcases abs_eq_abs.mp z with l|l
  · exact hp.1 (sub_eq_zero.mpr l)
  exact hp.2 (by rw [l];ring)

#print axioms separate_dense
end Five.Geo11
