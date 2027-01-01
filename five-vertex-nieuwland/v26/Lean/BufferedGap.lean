import BufferedRecord
/-! Three supporting lines suffice to refute every translation
at spread 19/20, everywhere in the indicated neighborhood. -/
namespace Five.BufferedRecord
open Tetra FourVertex Box7 Halo
open StableWeights (necessary restricted)
open Chord15 (base)
set_option maxHeartbeats 18000000
set_option maxRecDepth 38000

def line (x y : ℚ) (a b : Fin 3 → ℚ) (i : Vertex) :=
  let z := shotQ a b (gridQ 1000000000000 q i)
  x*z.1+y*z.2

def signs (x y : ℚ) (i : Vertex) (a h m : ℚ) : Prop :=
  line x y card.a card.b 0 ≤ a ∧ line x y card.a card.b 1 ≤ a ∧
  line x y card.a card.b 2 ≤ a ∧ line x y card.a card.b 3 ≤ h ∧
  line x y card.a card.b 4 ≤ h ∧ m ≤ line x y card.c card.d i

instance (x y i a h m) : Decidable (signs x y i a h m) := by unfold signs;infer_instance

theorem trio :
    signs (-95) 31 2 (279048/10000) (282103/10000) (805457/10000) ∧
    signs 85 53 1 (3250/10000) (607103/10000) (574039/10000) ∧
    signs 60 (-80) 0 (688312/10000) (138579/10000) 0 := by decide +kernel

noncomputable section

lemma read_line (x y : ℚ) (a b : Fin 3 → ℚ) (i : Vertex) :
    (line x y a b i : ℝ) = Center23.shadow (center q) (embed a) (embed b) (x,y) i := by
  rw [Center23.shadow,center,←gridQ_cast,←shotQ_cast]
  simp [line,Panel13.pay,transQ]

variable {L : ℝ} {z : Plane}
def system (L : ℝ) (z : Plane) :=
    necessary (center q) (embed card.a) (embed card.b) (embed card.c) (embed card.d)
      1.00722384 (19/20) 0.000052 L z

lemma cut (g : system L z) {x y a h m : ℚ} {i : Vertex} (f : signs x y i a h m) :
    1.00722384*(m:ℝ)+((x:ℝ)*z.1+(y:ℝ)*z.2)+((a:ℝ)-h)*L+min 0 ((a:ℝ)-h)*(19/20)
      ≤ (a:ℝ)+(1+1.00722384)*((|(x:ℝ)|+|(y:ℝ)|)*0.000052) := by
  obtain ⟨a0,a1,a2,b0,b1,u⟩ := f
  have lo : (m:ℝ) ≤ Center23.shadow (center q) (embed card.c) (embed card.d) (x,y) i := by
    rw [←read_line];exact_mod_cast u
  have h0 := g (x,y) a h i (by
    intro j hj
    rw [←read_line]
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact_mod_cast a0
    · exact_mod_cast a1
    exact_mod_cast a2)
    (by rw [←read_line];exact_mod_cast b0) (by rw [←read_line];exact_mod_cast b1)
  simp only [Panel13.pay,StableWeights.radius] at h0
  linarith only [h0,lo]

theorem blocked {Q : Solid} (h : neighborhood (center q) Q (3/100000)) :
    ¬restricted Q (embed card.a) (embed card.b) (embed card.c) (embed card.d)
      1.00722384 (19/20) := by
  have a := (check_iff _ _ _ _).mp safe.1
  have near (i) : ‖Q i-center q i‖≤0.000052 :=
    (Halo.radius h (by norm_num) i).trans (by norm_num)
  rintro ⟨t,l,w,L,u,v,f,r⟩
  have e : system L t := StableWeights.bound a.1 a.2.1 (by norm_num) near f r
  have k := cut e trio.1
  have j := cut e trio.2.1
  have n := cut e trio.2.2
  norm_num at k j n
  linarith only [k,j,n,u,v]

theorem together {Q : Solid} (h : neighborhood (center q) Q (3/100000)) (f : Meter.Full Q) :
    1.00722384 ≤ number (hull Q) ∧
    Triple22.fit (panel Q (embed card.a) (embed card.b)) (shot (embed card.c) (embed card.d) ∘ Q)
      1.00722384 ∧
    ¬restricted Q (embed card.a) (embed card.b) (embed card.c) (embed card.d)
      1.00722384 (19/20) := by
  refine ⟨lower h f,?_,blocked h⟩
  have a := (check_iff _ _ _ _).mp safe.1
  have p : 0<(3:ℝ)/100000 := by norm_num
  have gap : (1+1.00722384)*(1.733*(3/100000:ℝ))<((11/100000:ℚ):ℝ) := by norm_num
  refine ⟨transQ card.offset,fun i => ?_⟩
  have g : ∀ i, ∀ e : Plane, ‖e‖ ≤ ((11/100000:ℚ):ℝ) →
      (1.00722384:ℝ) • shot (embed card.c) (embed card.d) (center q i)+transQ card.offset+e
        ∈ panel (center q) (embed card.a) (embed card.b) := by
    intro j
    apply Halo.square (convex_convexHull ℝ _) (by norm_num)
    rintro x y (rfl|rfl) (rfl|rfl)
    · simpa only [Rat.cast_neg,panel,shift] using shifted safe.1 j
    · simpa only [Rat.cast_neg,panel,shift] using shifted safe.2.1 j
    · simpa only [Rat.cast_neg,panel,shift] using shifted safe.2.2.1 j
    exact shifted safe.2.2.2 j
  have z := Halo.residual a.1 a.2.1 (by norm_num) (by positivity) (Halo.radius h p) g i 0
    (by simpa using gap)
  rw [add_zero] at z
  exact interior_subset z
#print axioms trio
#print axioms blocked
#print axioms together
end
end Five.BufferedRecord
