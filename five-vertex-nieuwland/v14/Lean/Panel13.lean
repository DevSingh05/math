import FourContacts

/-! Recover a polygon by the oriented normals of all pairs, without
requiring a hull order or excluding projected collinearities. -/
noncomputable section
namespace Five.Panel13
open Tetra FourVertex Five.Open Set Metric
set_option maxHeartbeats 5200000
set_option maxRecDepth 29000

def pay (n p : Plane) := n.1*p.1+n.2*p.2
def left (p : Plane) : Plane := (p.2,-p.1)
def width (H : Panel) (n : Plane) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => pay n (H i))
def wide (H : Panel) := ∀ v : Plane, v ≠ 0 → ∀ i, ∃ j, pay v (H i) ≠ pay v (H j)
def normal (H : Panel) (i j : Vertex) := left (H i-H j)
def test (H : Panel) (x : Plane) :=
  ∀ i j, pay (normal H i j) x ≤ width H (normal H i j)

lemma hits (H : Panel) (n : Plane) : ∃ i, width H n = pay n (H i) := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => pay n (H i))
  exact ⟨i,h⟩

lemma support {H : Panel} {x : Plane} (hx : x ∈ convexHull ℝ (range H))
    (n : Plane) : pay n x ≤ width H n := by
  let f := n.1 • LinearMap.fst ℝ ℝ ℝ + n.2 • LinearMap.snd ℝ ℝ ℝ
  have sub : convexHull ℝ (range H) ⊆ {v | f v ≤ width H n} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear _)
    rintro _ ⟨i,rfl⟩
    exact Finset.le_sup' (f:=fun j => pay n (H j)) (Finset.mem_univ i)
  exact sub hx

lemma strict_separate {H : Panel} {x : Plane} (h : x ∉ convexHull ℝ (range H)) :
    ∃ n : Plane, ∀ i, pay n (H i) < pay n x := by
  obtain ⟨f,t,u,l⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range H))
    ((finite_range H).isCompact_convexHull ℝ).isClosed h
  let n : Plane := (f (1,0),f (0,1))
  have eq (v : Plane) : f v=pay n v := by
    calc
      _ = f (v.1 • ((1,0):Plane)+v.2 • ((0,1):Plane)) := by congr 1;ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul];simp only [n,pay,smul_eq_mul];ring
  refine ⟨n,fun i => ?_⟩
  rw [←eq,←eq]
  exact (u _ (subset_convexHull _ _ (mem_range_self i))).trans l

lemma shift (x n d : Plane) (t : ℝ) :
    pay (n+t • d) x = pay n x+t*pay d x := by
  simp [pay];ring

theorem supporting_pair {H : Panel} {x : Plane} (w : wide H)
    (z : x ∉ convexHull ℝ (range H)) :
    ∃ n : Plane, ∃ i j, H i ≠ H j ∧ pay n (H i) = pay n (H j) ∧
    (∀ k, pay n (H k) ≤ pay n (H i)) ∧ pay n (H i) < pay n x := by
  classical
  obtain ⟨n,f⟩ := strict_separate z
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => pay n (H i)) Finset.univ_nonempty
  let g := left (H i-x)
  have ng : g ≠ 0 := by
    intro h
    have h' : H i=x := by
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      simp only [g,left,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at a b
      exact Prod.ext (by linarith only [b]) (by linarith only [a])
    exact (f i).ne (congrArg (pay n) h')
  have gg : pay g (H i) = pay g x := by simp [g,pay,left];ring
  obtain ⟨j,k⟩ := w g ng i
  obtain ⟨d,e,p⟩ : ∃ d : Plane, pay d (H i) = pay d x ∧ pay d (H i) < pay d (H j) := by
    rcases k.lt_or_gt with u|u
    · exact ⟨g,gg,u⟩
    have neg (q : Plane) : pay (-g) q = -pay g q := by simp [pay];ring
    exact ⟨-g,by rw [neg,neg,gg],by rw [neg,neg];exact neg_lt_neg u⟩
  let inc (k) := pay d (H k)-pay d (H i)
  let gap (k) := pay n (H i)-pay n (H k)
  let S := Finset.univ.filter (fun k => 0 < inc k)
  obtain ⟨a,h,r⟩ := Finset.exists_min_image S (fun k => gap k/inc k)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr p⟩⟩
  have u := (Finset.mem_filter.mp h).2
  let t := gap a/inc a
  have q (k) : 0 ≤ gap k := sub_nonneg.mpr (hi _ (Finset.mem_univ k))
  have nt : 0 ≤ t := div_nonneg (q a) u.le
  refine ⟨n+t • d,i,a,?_,?_,?_,?_⟩
  · intro m;unfold inc at u;rw [m,sub_self] at u;exact lt_irrefl _ u
  · have l : t*inc a=gap a := div_mul_cancel₀ _ u.ne'
    rw [shift,shift];unfold gap inc at l;linarith only [l]
  · intro b
    have l : t*inc b ≤ gap b := by
      rcases le_or_gt (inc b) 0 with j|j
      · exact (mul_nonpos_of_nonneg_of_nonpos nt j).trans (q b)
      exact (le_div_iff₀ j).mp (r b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩))
    rw [shift,shift];unfold gap inc at l;linarith only [l]
  rw [shift,shift,e]
  exact add_lt_add_left (f i) _

lemma parallel {n a b : Plane} (h : pay n a=pay n b) (p : Plane) :
    ((a.1-b.1)^2+(a.2-b.2)^2)*pay n p =
    pay n (left (a-b))*pay (left (a-b)) p := by
  simp only [pay,left,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linear_combination ((a.1-b.1)*p.1+(a.2-b.2)*p.2)*h

theorem test_iff {H : Panel} (w : wide H) (x : Plane) :
    test H x ↔ x ∈ convexHull ℝ (range H) := by
  refine ⟨?_,fun m i j => support m _⟩
  intro t
  by_contra z
  obtain ⟨n,i,j,ne,h,hi,g⟩ := supporting_pair w z
  have pos : 0 < ((H i).1-(H j).1)^2+((H i).2-(H j).2)^2 := by
    by_contra! k
    exact ne (Prod.ext (by nlinarith only [k,sq_nonneg ((H i).2-(H j).2)])
      (by nlinarith only [k,sq_nonneg ((H i).1-(H j).1)]))
  have gap (k) := mul_lt_mul_of_pos_left ((hi k).trans_lt g) pos
  have split (k) : pay n (normal H i j)*pay (normal H i j) (H k) <
      pay n (normal H i j)*pay (normal H i j) x := by
    simpa only [normal,parallel h] using gap k
  rcases le_total 0 (pay n (normal H i j)) with d|d
  · obtain ⟨k,l⟩ := hits H (normal H i j)
    exact (split k).not_ge (mul_le_mul_of_nonneg_left ((t i j).trans_eq l) d)
  obtain ⟨k,l⟩ := hits H (normal H j i)
  have flip (p : Plane) : pay (normal H j i) p = -pay (normal H i j) p := by
    simp [pay,normal,left];ring
  have f := (t j i).trans_eq l
  rw [flip,flip,neg_le_neg_iff] at f
  exact (split k).not_ge (mul_le_mul_of_nonpos_left f d)

#print axioms test_iff
end Five.Panel13
