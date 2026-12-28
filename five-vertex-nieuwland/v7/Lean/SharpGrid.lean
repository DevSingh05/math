import RobustExtreme
noncomputable section
namespace Five.Cells
open FourVertex Meter Passage5 Tetra Set Metric Filter Topology
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def badRegion (s : ℝ) := feasible s ∩ {x | Extreme (geom x)}
theorem bad_open (s : ℝ) : IsOpen (badRegion s) :=
  (feasible_open s).inter (open_extreme.preimage geom_cont)

theorem lift {s : ℝ} {P : Solid} (h : Full P) (bad : number (hull P) < s) :
    (badRegion s).Nonempty := by
  have key : ∃ x, Full (geom x) ∧ Extreme (geom x) ∧ number (hull (geom x)) < s ∧ ‖x‖ ≤ 1 := by
    rcases lt_or_ge goal s with k|k
    · obtain ⟨x,f,e,r,b⟩ := bump_chart
      exact ⟨x,f,e,r.trans_lt k,b⟩
    obtain ⟨X,Y,Z,d,_,u,v⟩ := standard h
    refine ⟨vec X Y Z,?_⟩
    rw [chart _ _ _ d]
    exact ⟨u,TightBox.extreme_below u (v.trans_lt (bad.trans_le k)),v.trans_lt bad,size _ _ _ d⟩
  obtain ⟨x,f,e,r,b⟩ := key
  let U := {x : E | Full (geom x) ∧ number (hull (geom x)) < s} ∩ {x | Extreme (geom x)}
  have o : IsOpen U := ((Bracket.below_open (s:=s)).preimage geom_cont).inter
    (open_extreme.preimage geom_cont)
  have c : x ∈ closure (ball (0:E) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right];exact b
  have j := mem_closure_iff_nhds.mp c U (o.mem_nhds ⟨⟨f,r⟩,e⟩)
  obtain ⟨y,g,⟨v,k⟩,p⟩ := good.2.exists_mem_open (o.inter isOpen_ball) j
  exact ⟨y,⟨g,p,v⟩,k⟩

def testNumber (s : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ q, inGrid n q → Extreme (geom (grid n q)) →
    s ≤ number (hull (geom (grid n q)))

theorem equivalent (s : ℝ) :
    (∀ P : Nieuwland.Polyhedron, Label.Eligible P → s ≤ P.nieuwland) ↔ testNumber s := by
  constructor
  · intro h _ _ _ k _
    obtain ⟨a,b⟩ := Label.recover5 (genuine k.2) (inject k.2)
    exact (h _ a).trans_eq b
  · intro h Q e
    obtain ⟨P,f,_,g⟩ := Label.present Q e
    rw [g]
    by_contra! b
    obtain ⟨x,u⟩ := lift f b
    obtain ⟨n,⟨q,⟨j,o,_,k⟩,a⟩,m⟩ :=
      ((grid_near (bad_open s) u).and (eventually_gt_atTop 0)).exists
    rw [mem_ball,dist_zero_right] at o
    exact not_lt_of_ge (h n m q (intGrid m o j) a) k

theorem original_sharp_grid : OriginalClaim ↔ testNumber polyhedron.nieuwland :=
  equivalent _

def nearMiss (s : ℝ) (n : ℕ) (q : Fin 8 → ℤ) :=
  inGrid n q ∧ Extreme (geom (grid n q)) ∧ number (hull (geom (grid n q))) < s

theorem original_sharp_blocks :
    ¬OriginalClaim ↔ ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ q : Fin 8 → ℤ,
      ∀ r : Fin 8 → ℤ, (∀ i, |(r i:ℝ)| < d*n) → nearMiss polyhedron.nieuwland n (q+r) := by
  constructor
  · intro no
    unfold OriginalClaim at no
    push Not at no
    obtain ⟨Q,f,g⟩ := no
    obtain ⟨P,h,_,e⟩ := Label.present Q f
    obtain ⟨d,p,k⟩ := blocks (bad_open _) (lift h (e.symm.trans_lt g))
    refine ⟨d,p,?_⟩
    filter_upwards [k,eventually_gt_atTop 0] with n j l
    obtain ⟨q,t⟩ := j
    refine ⟨q,?_⟩
    intro r hr
    obtain ⟨⟨v,y,_,u⟩,a⟩ := t r hr
    rw [mem_ball,dist_zero_right] at y
    exact ⟨intGrid l y v,a,u⟩
  · rintro ⟨d,p,k⟩ h
    obtain ⟨n,⟨q,b⟩,l⟩ := (k.and (eventually_gt_atTop 0)).exists
    obtain ⟨a,m,t⟩ := b 0 (by intro i;rw [Pi.zero_apply,Int.cast_zero,abs_zero];positivity)
    exact not_lt_of_ge (original_sharp_grid.mp h n l _ a m) t

#print axioms equivalent
#print axioms original_sharp_grid
#print axioms original_sharp_blocks
end Five.Cells
