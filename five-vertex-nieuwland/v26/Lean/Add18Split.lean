import Tilt18
import Mathlib.Analysis.Convex.Join
/-! Every three points of the solid include a pair within one unit
whenever all vertex distances, except possibly the pole chord, are at most one.
The split is performed on a representation of each point. -/
noncomputable section
namespace Five.Add18
open Tetra FourVertex Real Chord15 Metric
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

def baseSet (P : Solid) := P '' (↑base : Set Vertex)
def broad (P : Solid) :=
  ∀ i ∈ base, ∀ j : Vertex, dist (P i) (P j) ≤ 1

lemma belt {P : Solid} (h : broad P) {x y : Space}
    (a : x∈convexHull ℝ (baseSet P)) (b : y∈hull P) : dist x y ≤ 1 := by
  have interior (i) (hi : i∈base) : dist (P i) y ≤ 1 := by
    have sub : hull P ⊆ closedBall (P i) 1 := by
      refine convexHull_min (Set.range_subset_iff.mpr ?_) (convex_closedBall _ _)
      intro j;rw [mem_closedBall,dist_comm];exact h i hi j
    rw [dist_comm];exact sub b
  have sub : convexHull ℝ (baseSet P) ⊆ closedBall y 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨j,k,rfl⟩;exact interior _ k
  exact sub a

lemma blend {P : Solid} (h : broad P) {x y w z : Space}
    (x0 : x∈convexHull ℝ (baseSet P)) (y0 : y∈convexHull ℝ (baseSet P))
    (w0 : w∈hull P) (z0 : z∈hull P) (close : dist w z≤1)
    {p q : Space} (p0 : p∈segment ℝ x w) (q0 : q∈segment ℝ y z) : dist p q ≤ 1 := by
  have sub : convexHull ℝ (baseSet P) ⊆ hull P :=
    convexHull_mono (Set.image_subset_range P _)
  have t : q∈hull P := (convex_convexHull ℝ _).segment_subset (sub y0) z0 q0
  have r : q ∈ closedBall w 1 := by
    apply (convex_closedBall w 1).segment_subset _ _ q0
    · exact belt h y0 w0
    rw [mem_closedBall,dist_comm];exact close
  apply (convex_closedBall q 1).segment_subset _ _ p0
  · exact belt h x0 t
  rw [mem_closedBall,dist_comm];exact r

def half (P : Solid) (p : Space) (i : Bool) :=
  ∃ x ∈ convexHull ℝ (baseSet P), ∃ w ∈ segment ℝ (P 3) (P 4),
    p ∈ segment ℝ x w ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ w=P 3+t • (P 4-P 3) ∧
      (if i then t≤1/2 else 1/2≤t)

lemma cut {P : Solid} {p : Space} (g : p∈hull P) : ∃ b, half P p b := by
  have e : Set.range P = baseSet P ∪ {P 3,P 4} := by
    ext x;constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl ⟨0,by decide,rfl⟩
      · exact Or.inl ⟨1,by decide,rfl⟩
      · exact Or.inl ⟨2,by decide,rfl⟩
      · exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr rfl)
    rintro (⟨i,_,rfl⟩|h)
    · exact ⟨i,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  have u : (baseSet P).Nonempty := ⟨P 0,0,by decide,rfl⟩
  rw [hull,e,convexHull_union u (Set.insert_nonempty _ _),convexHull_pair,mem_convexJoin] at g
  obtain ⟨x,k,w,m,z⟩ := g
  obtain ⟨a,b,i,j,f,y⟩ := m
  have eq : w=P 3+b • (P 4-P 3) := by
    rw [←y,show a=1-b by linarith]
    module
  refine ⟨decide (b≤1/2),x,k,w,⟨a,b,i,j,f,y⟩,z,b,j,by linarith,eq,?_⟩
  split <;> rename_i g <;> simp at g <;> linarith

lemma same {P : Solid} (h : broad P) {x y : Space} {i : Bool}
    (p : half P x i) (q : half P y i) : dist x y≤1 := by
  obtain ⟨a,k,w,m,z,u,l,r,e,o⟩ := p
  obtain ⟨b,j,v,n,f,t,g,s,d,y0⟩ := q
  have sv : segment ℝ (P 3) (P 4) ⊆ hull P :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_range_self _))
      (subset_convexHull ℝ _ (Set.mem_range_self _))
  refine blend h k j (sv m) (sv n) ?_ z f
  have len : dist (P 4) (P 3) ≤ 2 := by
    have c := h 0 (by decide) 4
    rw [dist_comm] at c
    linarith only [c,h 0 (by decide) 3,dist_triangle (P 4) (P 0) (P 3)]
  have u1 : |u-t|≤1/2 := by
    cases i <;> simp at o y0 <;> rw [abs_le] <;> constructor <;> linarith
  rw [e,d,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←dist_eq_norm]
  exact (mul_le_mul u1 len dist_nonneg (by norm_num)).trans (by norm_num)

theorem pair {P : Solid} (h : broad P) {x y z : Space}
    (a : x∈hull P) (b : y∈hull P) (c : z∈hull P) :
    dist x y≤1 ∨ dist x z≤1 ∨ dist y z≤1 := by
  obtain ⟨i,p⟩ := cut a
  obtain ⟨j,q⟩ := cut b
  obtain ⟨k,r⟩ := cut c
  by_cases f : i=j
  · subst j;exact Or.inl (same h p q)
  by_cases g : i=k
  · subst k;exact Or.inr (Or.inl (same h p r))
  have e : j=k := by cases i <;> cases j <;> cases k <;> tauto
  subst k;exact Or.inr (Or.inr (same h q r))
#print axioms pair
end Five.Add18
