import Middle
import Combine
noncomputable section
namespace Tetra
open Real
set_option maxHeartbeats 1600000

def foot (e : Edges) (i : I) := (1+e 0 i-e 1 i)/2
def ht (e : Edges) (i : I) := e 0 i - (foot e i)^2
def mixed (e : Edges) := (e 0 2 + e 0 3 - e 2 3)/2 - foot e 2 * foot e 3

theorem normalPSD {e : Edges} (rd : RegularData e) (ab : e 0 1 = 1)
    (ok : ¬ Impossible e) (u v : ℝ) :
    0 ≤ ht e 2*u^2 + 2*mixed e*u*v + ht e 3*v^2 := by
  let r := -(foot e 2*u+foot e 3*v)
  let w : Row := ![-r-u-v,r,u,v]
  have hz : ∑ i, w i = 0 := by simp [w,Fin.sum_univ_four]; ring
  have h : 0 ≤ energy e w := le_of_not_gt fun h => ok ⟨w,hz,h⟩
  have eq : energy e w = ht e 2*u^2 + 2*mixed e*u*v + ht e 3*v^2 := by
    rw [six rd,ab]
    simp [w,r,ht,mixed,foot]
    ring
  exact eq ▸ h

theorem coord {T Q D : ℝ} (small : Q ≤ T)
    (pos : ∀ u v : ℝ, 0 ≤ T*u^2+2*D*u*v+Q*v^2) :
    ∃ h u v : ℝ, 0 ≤ h ∧ 0 ≤ v ∧ u^2+v^2 ≤ 1 ∧
      h^2=T ∧ h^2*u=D ∧ h^2*(u^2+v^2)=Q := by
  have hQ : 0 ≤ Q := by simpa using pos 0 1
  rcases (hQ.trans small).eq_or_lt with z|p
  · exact ⟨0,0,0,le_rfl,le_rfl,by norm_num,by linarith,
      by linarith [pos 1 1,pos 1 (-1)],by linarith⟩
  have sq : D^2 ≤ T*Q := by
    apply le_of_mul_le_mul_left _ p
    linarith only [pos D (-T)]
  have ps : 0 ≤ Q/T-(D/T)^2 := by
    field_simp
    linarith
  have ha := Real.sq_sqrt ps
  have hb := Real.sq_sqrt p.le
  refine ⟨√T,D/T,√(Q/T-(D/T)^2),by positivity,by positivity,?_,hb,?_,?_⟩
  · linarith [(div_le_one p).mpr small]
  · rw [hb,mul_div_cancel₀ _ p.ne']
  · rw [hb,ha,add_sub_cancel, mul_div_cancel₀ _ p.ne']

def tx (x y : ℝ) : Row := ![0,1,x,y]
def ty (h u : ℝ) : Row := ![0,0,h,h*u]
def tz (h v : ℝ) : Row := ![0,0,0,h*v]

theorem faceView (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (h u v : ℝ) (eq : h^2=ht e 2) (ew : h^2*u=mixed e)
    (ev : h^2*(u^2+v^2)=ht e 3) :
    View e (tx (foot e 2) (foot e 3)) (ty h u) (tz h v) := by
  unfold ht at eq ev
  unfold mixed at ew
  unfold foot at eq ew ev ⊢
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [tx,ty,tz,rd.1,rd.2 1 0,rd.2 2 0,rd.2 2 1,rd.2 3 0,rd.2 3 1,rd.2 3 2] <;>
    linarith only [ab,eq,ew,ev]

theorem bary_face (x y h u U V : ℝ) (inside : Passage.Interior x h U V) :
    Inside (tx x y) (ty h u) U V := by
  obtain ⟨t,rfl,p,b,a⟩ := inside
  refine ⟨![1-(U-x*t)-t,U-x*t,t,0],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  all_goals simp [Fin.sum_univ_four,tx,ty]; ring

theorem oriented_thin {e : Edges} (rd : RegularData e) (ab : e 0 1 = 1)
    (ok : ¬ Impossible e) (large : ∀ i j, e i j ≤ 1)
    (low : ht e 2 < 1/9) (cmp : ht e 3 ≤ ht e 2) :
    Fits e (1015/1000) := by
  obtain ⟨h,u,v,h0,hv,hd,eq,ew,ev⟩ := coord cmp (normalPSD rd ab ok)
  have view := faceView e rd ab h u v eq ew ev
  let x := foot e 2
  let y := foot e 3
  let s : ℝ := 1015/1000
  have ps : 0 < s := by norm_num [s]
  rcases h0.eq_or_lt with z|p
  · subst h
    refine ⟨_,_,_,tz 0 v,ty 0 u, tx x y,view,?_,?_⟩
    · intro i j
      unfold x y
      linarith only [view i j]
    · intro i
      refine ⟨e₀,⟨?_,?_⟩,?_,?_⟩
      · intro k; fin_cases k <;> norm_num [e₀]
      all_goals fin_cases i <;> simp [e₀,Fin.sum_univ_four,tx,ty,tz]
  have c0 : h ≤ 1/3 := by nlinarith
  have c1 : x^2+h^2 ≤ 1 := by unfold x; unfold ht at eq; linarith [large 0 2]
  have c2 : (1-x)^2+h^2 ≤ 1 := by
    unfold ht foot at eq
    unfold x foot
    linarith [large 1 2]
  obtain ⟨c,d,X,Y,rot,i,j,k⟩ := Passage.thin_improved h x u v p c0 c1 c2 hv hd
  let U : Row := fun n => X/s + (c*ty h u n - d*tz h v n)
  let V : Row := fun n => Y/s + (d*ty h u n + c*tz h v n)
  refine ⟨_,_,_,U,V,tx x y,view,?_,?_⟩
  · intro m n
    unfold U V x y
    have scale := congrArg (fun q => q*((ty h u m-ty h u n)^2+(tz h v m-tz h v n)^2)) rot
    linarith only [view m n,scale]
  · intro n
    apply bary_face
    change Passage.Interior x h (s*U n) (s*V n)
    unfold U V
    rw [mul_add s, mul_add s (Y/s), mul_div_cancel₀ _ ps.ne', mul_div_cancel₀ _ ps.ne']
    fin_cases n
    · simpa [ty,tz] using i
    · simpa [ty,tz] using i
    · simp [ty,tz]
      convert j using 1 <;> unfold s <;> ring
    · simp [ty,tz]
      convert k using 1 <;> unfold s <;> ring

end Tetra
