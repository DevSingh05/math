import RationalFrame
import PlaneSigns
noncomputable section
namespace Five.Box7
open Tetra Tetra.Expansion FourVertex Five.Open Set Metric
open scoped RealInnerProductSpace
set_option maxHeartbeats 2500000

lemma axes (R : Rotation) :
    ∃ a b : Space, Ortho2 a b ∧ ∀ p, xy (R p) = shot a b p := by
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[0,1,0]
  refine ⟨R.symm a,R.symm b,?_,?_⟩
  · simp only [Ortho2,R.symm.inner_map_map,a,b,Five.triple];norm_num
  · intro p
    unfold shot
    have e (z : Space) : ⟪R.symm z,p⟫ = ⟪z,R p⟫ := by
      rw [←R.inner_map_map (R.symm z) p,R.apply_symm_apply]
    rw [e,e];simp [xy,a,b,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]

abbrev Params := (Space × Space) × (Space × Space) × Plane

def inView (P : Solid) (s : ℝ) (f : Params) : Prop :=
  ∀ i, positive (fun j => shot f.1.1 f.1.2 (P j))
    (s • shot f.2.1.1 f.2.1.2 (P i)+f.2.2)

lemma openView (P : Solid) (s : ℝ) : IsOpen {f | inView P s f} := by
  unfold inView
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have a : Continuous (fun f : Params => fun j : Vertex => shot f.1.1 f.1.2 (P j)) := by
    apply continuous_pi;intro j;unfold shot;fun_prop
  have b : Continuous (fun f : Params => s • shot f.2.1.1 f.2.1.2 (P i)+f.2.2) := by
    unfold shot;fun_prop
  exact openPositive.preimage (a.prodMk b)

theorem rational_positive {P : Solid} {s : ℝ} (h : passes (hull P) s) :
    ∃ (a b c d : Space) (x y : ℚ), ratVec a ∧ ratVec b ∧ ratVec c ∧ ratVec d ∧
      Ortho2 a b ∧ Ortho2 c d ∧ ∀ i, positive (fun j => shot a b (P j))
        (s • shot c d (P i)+((x:ℝ),(y:ℝ))) := by
  obtain ⟨R,S,t,_,_,_,u⟩ := (Open.test _ _).mp h
  obtain ⟨A,B,i,r⟩ := axes R
  obtain ⟨C,D,j,q⟩ := axes S
  have v : inView P s ((A,B),(C,D),t) := by
    intro k
    have e : Open.shadow P R = (fun j => shot A B (P j)) := funext fun j => r (P j)
    simpa only [e,q] using u k
  obtain ⟨ε,p,m⟩ := isOpen_iff.mp (openView P s) _ v
  obtain ⟨a,b,l,f,g,da,db⟩ := approx_frame i p
  obtain ⟨c,d,n,w,z,dc,dd⟩ := approx_frame j p
  have near (v : ℝ) : ∃ u : ℚ, dist (u:ℝ) v < ε := by
    obtain ⟨u,k,j⟩ := exists_rat_btwn (show v-ε < v+ε by linarith)
    exact ⟨u,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩
  obtain ⟨x,hx⟩ := near t.1
  obtain ⟨y,hy⟩ := near t.2
  have z' : inView P s ((a,b),(c,d),((x:ℝ),(y:ℝ))) := m (by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨⟨da,db⟩,⟨dc,dd⟩,hx,hy⟩)
  exact ⟨a,b,c,d,x,y,f,g,w,z,l,n,z'⟩

theorem rational_fit {P : Solid} {s : ℝ} (h : passes (hull P) s) :
    ∃ (a b c d : Space) (x y : ℚ), ratVec a ∧ ratVec b ∧ ratVec c ∧ ratVec d ∧
      Ortho2 a b ∧ Ortho2 c d ∧ ∀ i, signs (fun j => shot a b (P j))
        (s • shot c d (P i)+((x:ℝ),(y:ℝ))) := by
  obtain ⟨a,b,c,d,x,y,A,B,C,D,l,n,v⟩ := rational_positive h
  exact ⟨a,b,c,d,x,y,A,B,C,D,l,n,fun k => signs_of_positive (v k)⟩

#print axioms rational_fit
end Five.Box7
