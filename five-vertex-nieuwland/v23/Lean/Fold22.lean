import Diamond22
/-! A horizontal and a vertical row give a four-vertex opening.
The crossing and the height split become coordinates on the two
diagonals. Each can be folded independently to the lower half. -/
noncomputable section
namespace Five.Fold22
open Tetra FourVertex Real Tetra.Expansion Oblique14 Chord15
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

def map (L w g T i j : ℝ) (p : Plane) : Plane :=
  (L+i*w*p.1+j*g*p.2,j*T*p.2)

def shadow (K : Set Plane) (L w g T i j : ℝ) :=
  {p : Plane | map L w g T i j p ∈ K}

variable {K : Set Plane} {L w g T i j X r : ℝ}

lemma convex (k : Convex ℝ K) : Convex ℝ (shadow K L w g T i j) := by
  intro p a q b m n u v s
  have h := k (show map L w g T i j p∈K from a) (show map L w g T i j q∈K from b) u v s
  have e : map L w g T i j (m • p+n • q)=m • map L w g T i j p+n • map L w g T i j q := by
    ext <;> simp [map] <;> linarith only [congrArg (fun z => z*L) s]
  change map L w g T i j (m • p+n • q)∈K
  rw [e];exact h

lemma horiz (k : Diamond22.contains (shadow K L w g T i j) X r) :
    Diamond22.contains (shadow K (L+i*w) w g T (-i) j) (1-X) r := by
  simp only [Diamond22.contains,shadow,Set.mem_ofPred_eq,map] at k ⊢
  exact ⟨by convert k.2.1 using 2;ring,
    by convert k.1 using 2;ring,
    by convert k.2.2.1 using 2;ring,
    by convert k.2.2.2 using 2;ring⟩

lemma vert (k : Diamond22.contains (shadow K L w g T i j) X r) :
    Diamond22.contains (shadow K L w g T i (-j)) X (1-r) := by
  simp only [Diamond22.contains,shadow,Set.mem_ofPred_eq,map] at k ⊢
  exact ⟨by simpa using k.1,by simpa using k.2.1,
    by convert k.2.2.2 using 2 <;> ring,
    by convert k.2.2.1 using 2 <;> ring⟩

def folded (K : Set Plane) (w g T : ℝ) :=
  ∃ L i j X r : ℝ, i^2=1 ∧ j^2=1 ∧ 0≤X ∧ X≤1/2 ∧ 0≤r ∧ r≤1/2 ∧
    Diamond22.contains (shadow K L w g T i j) X r

theorem reduce (k : Diamond22.contains (shadow K L w g T 1 1) X r)
    (a : 0≤X) (b : X≤1) (c : 0≤r) (d : r≤1) : folded K w g T := by
  rcases le_total X (1/2) with x|x <;> rcases le_total r (1/2) with y|y
  · exact ⟨_,_,_,_,_,by norm_num,by norm_num,a,x,c,y,k⟩
  · exact ⟨_,_,_,_,_,by norm_num,by norm_num,a,x,by linarith,by linarith,vert k⟩
  · exact ⟨_,_,_,_,_,by norm_num,by norm_num,by linarith,by linarith,c,y,horiz k⟩
  exact ⟨_,_,_,_,_,by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith,vert (horiz k)⟩

lemma cross_section (cv : Convex ℝ K) {A B Z : ℝ} (a : (A,0)∈K) (b : (B,0)∈K) (z : (Z,0)∈K)
    (pw : 0<w) (l : w≤B-A) :
    ∃ L : ℝ, (L,0)∈K ∧ (L+w,0)∈K ∧ L≤Z ∧ Z≤L+w := by
  let u := min Z A
  let v := max Z B
  have k : (u,0)∈K := by unfold u;rw [min_def];split <;> assumption
  have j : (v,0)∈K := by unfold v;rw [max_def];split <;> assumption
  have w0 : u≤Z := min_le_left _ _
  have w1 : Z≤v := le_max_left _ _
  have t : u+w≤v := by linarith only [l,show u≤A from min_le_right _ _,show B≤v from le_max_right _ _]
  have m (x : ℝ) (x0 : u≤x) (x1 : x≤v) : (x,0)∈K := by
    have p : 0<v-u := by linarith
    have f := cv k j (div_nonneg (sub_nonneg.mpr x1) p.le) (div_nonneg (sub_nonneg.mpr x0) p.le)
      (by field_simp;ring)
    have e : ((x,0):Plane)=((v-x)/(v-u)) • (u,(0:ℝ))+((x-u)/(v-u)) • (v,(0:ℝ)) := by
      ext <;> simp;field_simp;ring
    rw [e];exact f
  rcases le_total Z (u+w) with x|x
  · exact ⟨u,k,m _ (by linarith) t,w0,x⟩
  exact ⟨Z-w,m _ (by linarith) (by linarith),by simpa using z,by linarith,by linarith⟩
#print axioms reduce
end Five.Fold22
