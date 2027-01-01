import Focus18Chart
/-! Choose a side by the pole sent toward the base, then choose
its ordering using the other pole. -/
noncomputable section
namespace Five.Focus18
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 5100000
set_option maxRecDepth 33000
variable {a h x y u p q v b t X Y Z I J K : ℝ}
variable {P : Solid} {i j m n o : Vertex} {F G : Space}

def Room (A B C v : ℝ) := Receiver A B C v ∨ Receiver B A C v

lemma select (host : Host P i j m F G a b h) (sg : t^2=1)
    (ids : ∀ k : Vertex, k=i ∨ k=j ∨ k=m ∨ k=n ∨ k=o)
    (dn : At (P n) (P i) F G a b h X Y Z) (up0 : At (P o) (P i) F G a b h I J K)
    (lz : t*P n 2= -u) (hz : t*P o 2=v) (pu : 0<u) (pv : 0<v)
    (nonneg : 0≤X ∧ 0≤Y ∧ 0≤Z)
    (room : 0.47634*u≤Z) (recip : Room I J K v) : Witness P s := by
  have l : t*P n 2 ≤ 0 := lz.trans_le (neg_nonpos.mpr pu.le)
  have b1 : 0≤t*P o 2 := pv.le.trans_eq hz.symm
  have k : 0.47634*(-(t*P n 2))≤Z := by rwa [lz,neg_neg]
  rcases recip with r|r
  · exact launch host sg ids dn up0 l b1 nonneg k (by rw [hz];exact r)
  have id (w : Vertex) : w=j ∨ w=i ∨ w=m ∨ w=n ∨ w=o := by
    have := ids w;tauto
  exact launch host.reverse sg id (dn.reverse host) (up0.reverse host) l b1
    ⟨nonneg.2.1,nonneg.1,nonneg.2.2⟩ k (by rw [hz];exact r)

def Feet (a h x y : ℝ) := 0≤A a h x y ∧ 0≤B a h x y ∧ 0≤y

def Routes (a h x y u p q v : ℝ) :=
    (0.47634*u≤y ∧ Room (A a h p q) (B a h p q) q v) ∨
    (0.47634*u≤A a h x y ∧ Room (B a h p q) q (A a h p q) v) ∨
    (0.47634*u≤B a h x y ∧ Room q (A a h p q) (B a h p q) v)

theorem route (base : Base a h) (pu : 0<u) (pv : 0<v) (low : Feet a h x y)
    (route : Routes a h x y u p q v) :
    Witness (family a h x y u p q v) s := by
  rcases route with g|g|g
  · exact select (host0 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
      (at0 a h x y (-u)) (at0 a h p q v) (by simp [family]) (by simp [family]) pu pv low g.1 g.2
  · exact select (host1 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
      (at1 a h x y (-u)) (at1 a h p q v) (by simp [family]) (by simp [family]) pu pv
      ⟨low.2.1,low.2.2,low.1⟩ g.1 g.2
  exact select (host2 base) (n:=3) (o:=4) (t:=1) (by norm_num) (by decide)
    (at2 a h x y (-u)) (at2 a h p q v) (by simp [family]) (by simp [family]) pu pv
    ⟨low.2.2,low.1,low.2.1⟩ g.1 g.2

theorem other (base : Base a h) (pu : 0<u) (pv : 0<v) (low : Feet a h p q)
    (route : Routes a h p q v x y u) :
    Witness (family a h x y u p q v) s := by
  rcases route with g|g|g
  · exact select (host0 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
      (at0 a h p q v) (at0 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu low g.1 g.2
  · exact select (host1 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
      (at1 a h p q v) (at1 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu
      ⟨low.2.1,low.2.2,low.1⟩ g.1 g.2
  exact select (host2 base) (n:=4) (o:=3) (t:=-1) (by norm_num) (by decide)
    (at2 a h p q v) (at2 a h x y (-u)) (by simp [family]) (by simp [family]) pv pu
    ⟨low.2.2,low.1,low.2.1⟩ g.1 g.2

def Covered (a h x y u p q v : ℝ) := Base a h ∧ 0<u ∧ 0<v ∧
    ((Feet a h x y ∧ Routes a h x y u p q v) ∨ (Feet a h p q ∧ Routes a h p q v x y u))

theorem lower (m : Covered a h x y u p q v) :
    2509/2491 ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨f,g,j,k⟩ := m
  have ph : 0<h := by linarith only [f.floor]
  apply Five.lower (Oblique14.full ph g) (by norm_num)
  rcases k with ⟨l,t⟩|⟨l,t⟩
  · exact route f g j l t
  exact other f g j l t
#print axioms lower
end Five.Focus18
