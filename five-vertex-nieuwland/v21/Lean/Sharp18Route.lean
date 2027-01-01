import Sharp18Select
/-! Adaptive side and pole selection. -/
noncomputable section
namespace Five.Sharp18
open Tetra FourVertex Real Oblique14
open Focus18 (A B c Base host0 host1 host2 at0 at1 at2 Feet s narrow)
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {a h x y u p q v b t : ℝ}

def Trigger (a h x y u : ℝ) :=
   (∃ w, Supports a (1-a) w ∧ w*u≤y) ∨
   (∃ w, Supports (1-a) (c a h) w ∧ w*u≤A a h x y) ∨
   (∃ w, Supports (c a h) a w ∧ w*u≤B a h x y)

def Center (a h x y u : ℝ) :=
    0.2058≤A a h x y ∧ 0.2058≤B a h x y ∧ 0.2058≤y ∧ u≤0.69

lemma concentrated (e : Base a h) (ex : narrow a h x y u) (hi : u≤0.69) :
    Center a h x y u := by
  unfold narrow Focus18.rate at ex
  unfold Center
  split_ands <;> linarith only [e.floor,ex,hi,Focus18.total a h x y]

theorem route (base : Base a h) (pu : 0<u) (pv : 0<v) (low : Feet a h x y)
    (r : Center a h p q v) (hit : Trigger a h x y u) :
    Witness (family a h x y u p q v) s := by
  rcases hit with ⟨w,k,l⟩|⟨w,k,l⟩|⟨w,k,l⟩
  · exact select k (host0 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
      (at0 a h x y (-u)) (at0 a h p q v) (by simp [family]) (by simp [family]) pu pv low l r
  · exact select k (host1 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
      (at1 a h x y (-u)) (at1 a h p q v) (by simp [family]) (by simp [family]) pu pv
      ⟨low.2.1,low.2.2,low.1⟩ l ⟨r.2.1,r.2.2.1,r.1,r.2.2.2⟩
  exact select k (host2 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
    (at2 a h x y (-u)) (at2 a h p q v) (by simp [family]) (by simp [family]) pu pv
    ⟨low.2.2,low.1,low.2.1⟩ l ⟨r.2.2.1,r.1,r.2.1,r.2.2.2⟩

theorem other (base : Base a h) (pu : 0<u) (pv : 0<v) (low : Feet a h p q)
    (r : Center a h x y u) (hit : Trigger a h p q v) :
    Witness (family a h x y u p q v) s := by
  rcases hit with ⟨w,k,l⟩|⟨w,k,l⟩|⟨w,k,l⟩
  · exact select k (host0 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
      (at0 a h p q v) (at0 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu low l r
  · exact select k (host1 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
      (at1 a h p q v) (at1 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu
      ⟨low.2.1,low.2.2,low.1⟩ l ⟨r.2.1,r.2.2.1,r.1,r.2.2.2⟩
  exact select k (host2 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
    (at2 a h p q v) (at2 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu
    ⟨low.2.2,low.1,low.2.1⟩ l ⟨r.2.2.1,r.1,r.2.1,r.2.2.2⟩

def Covered (a h x y u p q v : ℝ) :=
  Focus18.Covered a h x y u p q v ∨
  (Base a h ∧ 0<u ∧ 0<v ∧
    ((Feet a h x y ∧ Center a h p q v ∧ Trigger a h x y u) ∨
    (Feet a h p q ∧ Center a h x y u ∧ Trigger a h p q v)))

theorem lower (m : Covered a h x y u p q v) :
    2509/2491 ≤ number (hull (family a h x y u p q v)) := by
  rcases m with m|⟨f,g,j,k⟩
  · exact Focus18.lower m
  have ph : 0<h := by linarith only [f.floor]
  apply Five.lower (Oblique14.full ph g) (by norm_num)
  rcases k with ⟨l,r,w⟩|⟨l,r,w⟩
  · exact route f g j l r w
  exact other f g j l r w

def residual (a h x y u : ℝ) := narrow a h x y u ∧ ¬Trigger a h x y u

theorem missed (base : Base a h) (pu : 0<u) (pv : 0<v) (hu : u≤0.69) (hv : v≤0.69)
    (f : Focus18.ready a h x y u) (g : Focus18.ready a h p q v)
    (bad : ¬Covered a h x y u p q v) :
    residual a h x y u ∧ residual a h p q v := by
  have j := not_not.mp (fun w => bad (Or.inl ((Focus18.precise base pu pv f g).mpr w)))
  have d : Feet a h x y := ⟨f.1,f.2.1,f.2.2.1⟩
  have e : Feet a h p q := ⟨g.1,g.2.1,g.2.2.1⟩
  refine ⟨⟨j.1,fun k => bad (.inr ⟨base,pu,pv,.inl ⟨d,concentrated base j.2 hv,k⟩⟩)⟩,j.2,?_⟩
  exact fun k => bad (.inr ⟨base,pu,pv,.inr ⟨e,concentrated base j.1 hu,k⟩⟩)

theorem disk (m : Covered a h x y u p q v) :
    Passage13.sufficient (family a h x y u p q v) := by
  have z : Base a h ∧ 0<u := by
    rcases m with c|c <;> exact ⟨c.1,c.2.1⟩
  exact (Disk13.at_least (Oblique14.full (by linarith only [z.1.floor]) z.2)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    ((by linarith only [Origin.scale_interval.2] : Origin.scale ≤ 2509/2491).trans (lower m))
#print axioms lower
#print axioms disk
#print axioms missed
end Five.Sharp18
