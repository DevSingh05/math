import Criterion
import Tilt
noncomputable section
namespace Tetra
open Real
set_option maxHeartbeats 1600000

theorem sliver : Passage.Works (16/100) (213/200) := by
  apply (Passage.law (16/100) (213/200) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
  norm_num [Passage.inferred]


theorem room_inside (x y h u X t : ℝ) (m : Room x X t) :
    Inside (tx x y) (ty h u) (213/200*X) (213/200*(h*t)) := by
  obtain ⟨pt,l,q⟩ := m
  let z := 213/200*t
  let b := 213/200*X-x*z
  refine ⟨![1-b-z,b,z,0],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [b,z] <;> linarith
  all_goals simp [b,z,Fin.sum_univ_four,tx,ty]; ring

theorem tilted_view {e : Edges} {X Y Z : Row} (view : View e X Y Z)
    (c p a b l : ℝ) (cp : c^2+p^2=1) (ab : a^2+b^2=1) :
    View e (fun i => l+c*X i+p*(a*Z i-b*Y i))
      (fun i => a*Y i+b*Z i) (fun i => -p*X i+c*(a*Z i-b*Y i)) := by
  intro i j
  have ca := congrArg (fun s => s*((X i-X j)^2+((a*Z i-b*Y i)-(a*Z j-b*Y j))^2)) cp
  have db := congrArg (fun s => s*((Y i-Y j)^2+(Z i-Z j)^2)) ab
  linarith only [ca,db,view i j]

theorem tilt_fits {e : Edges} {x y h u v : ℝ} (view : View e (tx x y) (ty h u) (tz h v))
    (pose : Tilt x y h u v) : Fits e (213/200) := by
  obtain ⟨c,p,a,b,l,cp,ab,A,B,C,D⟩ := pose
  refine ⟨_,_,_,_,_,_,view,tilted_view view c p a b l cp ab,?_⟩
  intro i
  fin_cases i
  · simpa [tx,ty,tz] using room_inside x y h u _ _ A
  · simpa [tx,ty,tz] using room_inside x y h u _ _ B
  · simp [tx,ty,tz]
    convert room_inside x y h u _ _ C using 1 <;> simp [tx,ty] <;> ring
  · simp [tx,ty,tz]
    convert room_inside x y h u _ _ D using 1 <;> simp [tx,ty] <;> ring

theorem oriented_quarter {e : Edges} (rd : RegularData e) (ab : e 0 1 = 1)
    (ok : ¬ Impossible e) (large : ∀ i j, e i j ≤ 1)
    (low : ht e 2 < 1/16) (cmp : ht e 3 ≤ ht e 2) :
    Fits e (213/200) := by
  obtain ⟨h,u,v,h0,hv,hd,eq,ew,ev⟩ := coord cmp (normalPSD rd ab ok)
  have view := faceView e rd ab h u v eq ew ev
  let x := foot e 2
  let y := foot e 3
  let s : ℝ := 213/200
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
  have c0 : h ≤ 1/4 := by nlinarith
  have c1 : x^2+h^2 ≤ 1 := by unfold x; unfold ht at eq; linarith [large 0 2]
  have c2 : (1-x)^2+h^2 ≤ 1 := by
    unfold ht foot at eq
    unfold x foot
    linarith [large 1 2]
  have choice : Passage.StrictFit x h u v s ∨ Tilt x y h u v := by
    rcases le_total h (16/100) with tiny | h16
    · exact Or.inl (sliver h x u v p tiny c1 c2 hv hd)
    by_cases easy : (7/100 ≤ x ∧ x ≤ 93/100) ∨ u ≤ 35/100 ∨ v ≤ 822/1000
    · exact Or.inl (Passage.critBound p c0 c1 c2 hv hd easy)
    right
    push Not at easy
    obtain ⟨easy,hu,hw⟩ := easy
    have px : 0 ≤ x := by nlinarith [sq_nonneg h]
    have qx : x ≤ 1 := by nlinarith [sq_nonneg h]
    have q3 : 0 ≤ ht e 3 := by rw [← ev]; positivity
    have py : 0 ≤ y := by
      unfold ht at q3
      unfold y
      unfold foot at q3 ⊢
      linarith only [q3,large 1 3,sq_nonneg ((1+e 0 3-e 1 3)/2)]
    have qy : y ≤ 1 := by
      unfold ht at q3
      unfold y
      nlinarith [large 0 3]
    rcases le_total x (7/100) with h₁|h₂
    · exact tilted px h₁ py qy p c0 h16 hu.le hw.le hd
    · apply tilt_mirror
      exact tilted (by linarith) (by linarith [easy h₂]) (by linarith) (by linarith)
        p c0 h16 hu.le hw.le hd
  rcases choice with cut|tilt
  case inr => exact tilt_fits view tilt
  obtain ⟨c,d,X,Y,rot,i,j,k⟩ := cut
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

#print axioms oriented_quarter
end Tetra
