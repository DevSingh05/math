import Passage13
/-! Tilt the moving edge until it is parallel to the edge from the
host origin to the taller pole. The pole feet can vary independently. -/
noncomputable section
namespace Five.Oblique14
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 34000

def reach (a h x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ h ∧ a*y ≤ h*x ∧ h*x+(1-a)*y ≤ h

def choose (a : ℝ) := if a ≤ 1/2 then (1:ℝ) else -1
lemma sign (a : ℝ) : choose a ^ 2 = 1 := by unfold choose;split <;>norm_num

lemma place {a h x y : ℝ} (ph : 0<h) (bounds : 0 ≤ a ∧ a ≤ 1)
    (p : reach a h x y) :
    let w := y/h
    let e := 1/2+choose a*(x-a)
    0 ≤ w ∧ w ≤ 1 ∧ w/2 ≤ e ∧ e ≤ 1.5-w := by
  obtain ⟨l,u,s,t⟩ := p
  dsimp only
  refine ⟨div_nonneg l ph.le,(div_le_one ph).mpr u,?_⟩
  unfold choose
  split <;> rename_i k
  · have e := mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr u)
    have f := mul_nonneg bounds.1 (sub_nonneg.mpr u)
    constructor <;> field_simp <;> linarith only [s,t,e,f]
  have e := mul_nonneg (sub_nonneg.mpr (not_le.mp k).le) (sub_nonneg.mpr u)
  have f := mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr u)
  constructor <;> field_simp <;> linarith only [s,t,e,f]

def radius (t b : ℝ) := √(t^2+b^2)
def limit (h t b : ℝ) := max 1.5 (1/2+h*(b^2-t*(1-t))/b)
def rate (h t b : ℝ) := radius t b / limit h t b

lemma length {t b : ℝ} (_pb : 0<b) : b ≤ radius t b :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])

lemma cost {t b h e y : ℝ} (pb : 0 < b) (ph : 0<h)
    (p : 0 ≤ y/h ∧ y/h ≤ 1 ∧ y/h/2 ≤ e ∧ e ≤ 1.5-y/h)
    (angle : 2*t*h ≤ b) :
    0 ≤ b*e-t*y ∧ b*e+(b^2-t*(1-t))*y ≤ b*limit h t b := by
  let w := y/h
  let c := b^2-t*(1-t)
  have wy : w*h=y := div_mul_cancel₀ _ ph.ne'
  have pl : 0 ≤ w := p.1
  have pu : w ≤ 1 := p.2.1
  have le := mul_le_mul_of_nonneg_left p.2.2.1 pb.le
  have ue : b*e ≤ b*(1.5-w) := mul_le_mul_of_nonneg_left p.2.2.2 pb.le
  have a : w*(2*t*h) ≤ w*b := mul_le_mul_of_nonneg_left angle pl
  constructor
  · change b*(w/2) ≤ b*e at le
    linarith only [a,le,congrArg (fun z => z*t) wy]
  have g : b*1.5 ≤ b*limit h t b := mul_le_mul_of_nonneg_left (le_max_left _ _) pb.le
  have j : b*(1/2+h*c/b) ≤ b*limit h t b := mul_le_mul_of_nonneg_left (le_max_right _ _) pb.le
  rw [mul_add,mul_div_cancel₀ _ pb.ne'] at j
  have l := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr pu)
  have r := mul_le_mul_of_nonneg_left j pl
  change b*e+c*y ≤ _
  linarith only [ue,l,r,congrArg (fun z => z*c) wy]

def horiz (e t b : ℝ) : Space := !₂[e*t/radius t b,b/radius t b,0]
def vert (e t b : ℝ) : Space := !₂[e*b/radius t b,-t/radius t b,0]
lemma unit {e t b : ℝ} (sq : e^2=1) (p : 0<b) :
    Ortho2 (horiz e t b) (vert e t b) := by
  have l := p.trans_le (length (t:=t) p)
  have s : radius t b^2=t^2+b^2 := Real.sq_sqrt (by positivity)
  simp only [Ortho2,horiz,vert,Five.triple]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  all_goals linarith only [s,congrArg (fun a => a*b*t) sq,congrArg (fun a => a*b^2) sq,congrArg (fun a => a*t^2) sq]

def F : Space := !₂[1,0,0]
def G (e : ℝ) : Space := !₂[0,0,e]
def offset (a h t b : ℝ) : Plane :=
  let k := (1/2-choose a*a)/limit h t b
  (t*k,b*k)

lemma aligned (a h t b : ℝ) (p : 0<b) (z : Space) :
    let w := 1/2+choose a*(z 0-a)
    rate h t b • shot (horiz (choose a) t b) (vert (choose a) t b) z + offset a h t b =
      ((t*w+b*z 1)/limit h t b,(b*w-t*z 1)/limit h t b) := by
  have d : 0 < radius t b := p.trans_le (length p)
  have k : 0 < limit h t b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1.5) (le_max_left _ _)
  ext <;> simp [shot,horiz,vert,rate,offset,Shadow9.dot] <;> field_simp <;> ring

theorem fit {a h t b e : ℝ} (p : 0<b) (ph : 0<h)
    (av : 0≤a ∧ a≤1) (angle : 2*t*h ≤ b)
    (se : e^2=1) {Q : Solid} (u : Q 0= !₂[0,0,0]) (v : Q 1= !₂[1,0,0])
    (anchor : ∃ j, Q j 0=t ∧ e*Q j 2=b)
    (domain : ∀ i, reach a h (Q i 0) (Q i 1)) :
    Witness Q (rate h t b) := by
  let S := panel Q F (G e)
  have axis (i) : (Q i 0,e*Q i 2) ∈ S := by
    have g : shot F (G e) (Q i) = (Q i 0,e*Q i 2) := by simp [shot,F,G,Shadow9.dot]
    rw [←g];exact Five.corner i
  have l : ((0,0):Plane) ∈ S := by simpa [u] using axis 0
  have r : ((1,0):Plane) ∈ S := by simpa [v] using axis 1
  obtain ⟨j,k,w⟩ := anchor
  have q : (t,b) ∈ S := by rw [←k,←w];exact axis j
  have o : Ortho2 F (G e) := by simp only [F,G,Ortho2,Five.triple];norm_num [←sq,se]
  refine ⟨F,G e,_,_,offset a h t b,o,unit (t:=t) (sign a) p,?_⟩
  intro i
  have g := cost (t:=t) p ph (place ph av (domain i)) angle
  let W := 1/2+choose a*(Q i 0-a)
  change 0 ≤ b*W-t*Q i 1 ∧ b*W+(b^2-t*(1-t))*Q i 1 ≤ b*limit h t b at g
  have m : 0 < limit h t b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1.5) (le_max_left _ _)
  rw [aligned a h t b p]
  change ((t*W+b*Q i 1)/limit h t b,(b*W-t*Q i 1)/limit h t b) ∈ S
  apply triangle (convex_convexHull ℝ _) _ _ _ l r q
  · norm_num [area];exact p
  · norm_num [area];exact div_nonneg g.1 m.le
  · norm_num [area]
    field_simp
    linarith only [g.2]
  · norm_num [area]
    have y := mul_nonneg (show 0≤b^2+t^2 by positivity) (domain i).1
    field_simp
    linarith only [y]

theorem large {h t b : ℝ} (height : 4≤b)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (ph : 0<h) (small : h ≤ 0.8661) :
    1.008 ≤ rate h t b := by
  have p : 0<b := by linarith
  have k : 0 < limit h t b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1.5) (le_max_left _ _)
  rw [rate,le_div_iff₀ k]
  apply le_trans _ (length p)
  have cost : limit h t b ≤ 1/2+0.8661*b := by
    apply max_le (by linarith)
    apply add_le_add_right
    rw [div_le_iff₀ p]
    linarith only [mul_nonneg ph.le (mul_nonneg t0 (sub_nonneg.mpr t1)),
      mul_le_mul_of_nonneg_right small (sq_nonneg b)]
  linarith only [cost,height]
#print axioms fit
#print axioms large
end Five.Oblique14
