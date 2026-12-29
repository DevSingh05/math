import GlobalAttempt

/-! A projected host can use two different apexes on opposite sides
of the diameter. The vertical translation is fixed on a box. The
horizontal translation is recovered separately at each point. -/
noncomputable section
namespace Five.Diamond9
open Tetra Set FourVertex Tetra.Expansion
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def band (a h x y : ℝ) : Prop := a/h*y ≤ x ∧ (1-a)/h*y ≤ 1-x

lemma top {S : Set Plane} (cv : Convex ℝ S)
    (u : ((0,0):Plane) ∈ S) (v : ((1,0):Plane) ∈ S)
    {a h x y : ℝ} (m : (a,h) ∈ S) (p : 0 < h) (n : 0 ≤ y)
    (w : band a h x y) : (x,y) ∈ S := by
  obtain ⟨l,r⟩ := w
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at l r
  apply triangle cv _ _ _ u v m
  · simpa [area] using p
  · simpa [area] using n
  · simp only [area];linarith only [r]
  · simp only [area];linarith only [l]

lemma bottom {S : Set Plane} (cv : Convex ℝ S)
    (u : ((0,0):Plane) ∈ S) (v : ((1,0):Plane) ∈ S)
    {a h x y : ℝ} (m : (a,h) ∈ S) (p : h < 0) (n : y ≤ 0)
    (w : band a h x y) : (x,y) ∈ S := by
  obtain ⟨l,r⟩ := w
  rw [div_mul_eq_mul_div,div_le_iff_of_neg p] at l r
  apply triangle cv _ _ _ v u m
  · simp only [area];linarith
  · simp only [area];linarith
  · simp only [area];linarith only [l]
  · simp only [area];linarith only [r]

lemma reduce {S : Set Plane} (cv : Convex ℝ S)
    (u : ((0,0):Plane) ∈ S) (v : ((1,0):Plane) ∈ S)
    {a h H : ℝ} (m : (a,H) ∈ S) (p : 0 ≤ a ∧ a ≤ 1)
    (k : (0 < h ∧ h ≤ H) ∨ (h < 0 ∧ H ≤ h)) : (a,h) ∈ S := by
  have n : (a,0) ∈ S := by
    have e := cv u v (sub_nonneg.mpr p.2) p.1 (by ring)
    simpa [Prod.smul_mk,Prod.mk_add_mk] using e
  have l : 0 ≤ h/H ∧ h/H ≤ 1 := by
    rcases k with k|k
    · exact ⟨div_nonneg k.1.le (k.1.le.trans k.2),(div_le_one (k.1.trans_le k.2)).mpr k.2⟩
    exact ⟨div_nonneg_of_nonpos k.1.le (k.2.trans k.1.le),
      (div_le_iff_of_neg (k.2.trans_lt k.1)).mpr (by linarith)⟩
  have z : H ≠ 0 := by rcases k with k|k <;> linarith
  have f := cv n m (sub_nonneg.mpr l.2) l.1 (by ring)
  convert f using 1
  ext <;> simp [div_mul_cancel₀ _ z]
  ring

abbrev Sides := Bool → ℝ
abbrev Values := Vertex → ℝ
def constraint (a h : Sides) (X Y : Values) : Prop :=
  ∀ b c i j, a b/h b*Y i-X i+(1-a c)/h c*Y j+X j ≤ 1

theorem interval (a h : Sides) (X Y : Values) :
    constraint a h X Y ↔ ∃ t : ℝ, ∀ b i, band (a b) (h b) (X i+t) (Y i) := by
  constructor
  · intro e
    let f := fun k : Bool × Vertex => a k.1/h k.1*Y k.2-X k.2
    obtain ⟨k,_,m⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    refine ⟨f k,fun b i => ?_⟩
    have t := m (b,i) (Finset.mem_univ _)
    dsimp [f] at t ⊢
    exact ⟨by linarith only [t],by linarith only [e k.1 b k.2 i]⟩
  · rintro ⟨t,h⟩ b c i j
    linarith only [(h b i).1,(h c j).2]


/-- All four pairs of endpoints, using a single choice at a repeated apex. -/
abbrev Pattern := Bool → Bool
def endpoint (L U : Sides) (e : Pattern) (i : Bool) := if e i then U i else L i

lemma choose_end {L U x : Sides} (b : ∀ i, L i ≤ x i ∧ x i ≤ U i) (m : Sides) :
    ∃ e : Pattern, ∀ i, x i * m i ≤ endpoint L U e i * m i := by
  refine ⟨fun i => decide (0 ≤ m i),?_⟩
  intro i
  by_cases p : 0 ≤ m i
  · simpa [endpoint,p] using mul_le_mul_of_nonneg_right (b i).2 p
  · simpa [endpoint,p] using mul_le_mul_of_nonpos_right (b i).1 (le_of_not_ge p)

theorem extend {L U a h : Sides} {X Y : Values}
    (b : ∀ i, L i ≤ a i ∧ a i ≤ U i)
    (test : ∀ e, constraint (endpoint L U e) h X Y) :
    constraint a h X Y := by
  intro i j m n
  by_cases same : i=j
  · subst j
    obtain ⟨e,g⟩ := choose_end b (fun _ => (Y m-Y n)/h i)
    have r := test e i i m n
    have u := g i
    simp only [div_eq_mul_inv] at r u ⊢
    linarith only [r,u]
  · obtain ⟨e,g⟩ := choose_end b (fun k => if k=i then Y m/h i else -Y n/h j)
    have r := test e i j m n
    have u := g i
    have v := g j
    simp only [ite_true,ite_eq_right (Ne.symm same)] at u v
    simp only [div_eq_mul_inv] at r u v ⊢
    linarith only [r,u,v]

/-- Horizontal translation can depend on the solid. The same vertical
translation applies throughout the entire box. If there is no lower
apex, all translated plug points must be on or above the diameter. -/
theorem geometry {P : Solid} {s w : ℝ} {A B C D : Space}
    {L U a h : Sides} {X Y : Values}
    (host : Ortho2 A B) (plug : Ortho2 C D)
    (o : ((0,0):Plane) ∈ panel P A B) (u : ((1,0):Plane) ∈ panel P A B)
    (peaks : ∀ i, (a i,h i) ∈ panel P A B)
    (upper : 0 < h false) (lower : h true < 0 ∨ ∀ i, 0 ≤ Y i)
    (bounds : ∀ i, L i ≤ a i ∧ a i ≤ U i)
    (proj : ∀ i, (s • shot C D (P i)).1 = X i ∧ (s • shot C D (P i)).2 + w = Y i)
    (test : ∀ e, constraint (endpoint L U e) h X Y) :
    Witness P s := by
  obtain ⟨t,v⟩ := (interval a h X Y).mp (extend bounds test)
  refine ⟨A,B,C,D,(t,w),host,plug,?_⟩
  intro i
  have eq : s • shot C D (P i)+(t,w) = (X i+t,Y i) := by
    exact Prod.ext (congrArg (· + t) (proj i).1) (proj i).2
  rw [eq]
  rcases le_or_gt 0 (Y i) with l|l
  · exact top (convex_convexHull ℝ _) o u (peaks false) upper l (v false i)
  · have neg := lower.resolve_right (fun q => l.not_ge (q i))
    exact bottom (convex_convexHull ℝ _) o u (peaks true) neg l.le (v true i)

#print axioms geometry
end Five.Diamond9
