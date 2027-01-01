import Envelope24
/-! A sharp, uniform price for limiting the range of the pole
masses. The equatorial triangle meets the pole segment. -/
noncomputable section
namespace Five.Retain24
open Tetra FourVertex Segment23 Stack23
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

def band (a h : ℝ) (W D : Plane) (Y : Vertex → Plane) (s b : ℝ) :=
  ∃ L : ℝ, 0≤L ∧ L+b≤1 ∧ ∃ t : Plane, ∀ i, ∃ l : ℝ, L≤l ∧ l≤L+b ∧
    s • Y i+t-l • W ∈ aperture a h l D
def meets (a h : ℝ) (W D : Plane) :=
  ∃ r : ℝ, 0≤r ∧ r≤1 ∧ let Z := W+r • D; 0≤Z.2 ∧ a*Z.2≤h*Z.1 ∧ h*Z.1+(1-a)*Z.2≤h

def factor (b : ℝ) := (1+b)/2

variable {a h b s r l : ℝ} {Y : Vertex → Plane} {W D Z : Plane}

theorem full (p : 0<h) :
    band a h W D Y s 1 ↔ Triple22.fit (polygon a h W D) Y s := by
  constructor
  · rintro ⟨L,hL,k,t,g⟩
    refine ⟨t,fun i => ?_⟩
    obtain ⟨u,_,_,e⟩ := g i
    exact Stack23.lift p e
  rintro ⟨t,k⟩
  refine ⟨0,le_rfl,by norm_num,t,fun i => ?_⟩
  simpa only [zero_add] using (Stack23.union p).mp (k i)

theorem change_mass (p : 0≤b) (q : b≤1)
    (r0 : 0≤r) (r1 : r≤1)
    (f : let R := W+r • D
         0≤R.2 ∧ a*R.2≤h*R.1 ∧ h*R.1+(1-a)*R.2≤h)
    (l0 : 0≤l) (l1 : l≤1) (g : Z-l • W ∈ aperture a h l D) :
    let c := factor b
    ∃ m : ℝ, 1-c ≤ m ∧ m ≤ 1-c+b ∧
      c • Z+(1-c) • (W+r • D)-m • W ∈ aperture a h m D := by
  intro c
  obtain ⟨w,w0,w1,v⟩ := g
  let m := 1-c+b*l
  let u := c*w+(1-c)*(1-l)*r
  let A := Z-l • W-w • D
  let R := W+r • D
  have e : 2*c=1+b := by unfold c factor;ring
  have t : 0≤c := by linarith only [e,p]
  have j : 0≤1-c := by linarith only [e,q]
  have k := mul_nonneg j (sub_nonneg.mpr l1)
  have z := mul_nonneg j l0
  have m1 : m=c*l+(1-c)*(1-l) := by unfold m;linear_combination -l*e
  have m2 : 1-m=c*(1-l)+(1-c)*l := by rw [m1];ring
  refine ⟨m,le_add_of_nonneg_right (mul_nonneg p l0),
    add_le_add le_rfl (mul_le_of_le_one_right p l1),u,?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg t w0) (mul_nonneg k r0)
  · rw [m1]
    exact add_le_add (mul_le_mul_of_nonneg_left w1 t) (mul_le_of_le_one_right k r1)
  have eq : c • Z+(1-c) • (W+r • D)-m • W-u • D =
      c • A+((1-c)*l) • R := by
    rw [m1]
    ext <;> simp [A,R,u] <;> ring
  change (0≤A.2 ∧ a*A.2≤h*A.1 ∧ h*A.1+(1-a)*A.2≤h*(1-l)) at v
  change (0≤R.2 ∧ a*R.2≤h*R.1 ∧ h*R.1+(1-a)*R.2≤h) at f
  simp only [eq,m2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg t v.1) (mul_nonneg z f.1),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left v.2.1 t,mul_le_mul_of_nonneg_left f.2.1 z]
  linarith only [mul_le_mul_of_nonneg_left v.2.2 t,mul_le_mul_of_nonneg_left f.2.2 z]

theorem retain (ph : 0<h) (p : 0≤b) (q : b≤1)
    (f : meets a h W D) (g : Triple22.fit (polygon a h W D) Y s) :
    band a h W D Y (factor b*s) b := by
  obtain ⟨r,r0,r1,hR⟩ := f
  obtain ⟨t,v⟩ := g
  refine ⟨1-factor b,by unfold factor;linarith,by unfold factor;linarith,
    factor b • t+(1-factor b) • (W+r • D),fun i => ?_⟩
  obtain ⟨l,l0,l1,ok⟩ := (Stack23.union ph).mp (v i)
  rw [←add_assoc,mul_smul,←smul_add]
  exact change_mass p q r0 r1 hR l0 l1 ok
#print axioms full
#print axioms change_mass
#print axioms retain
end Five.Retain24
