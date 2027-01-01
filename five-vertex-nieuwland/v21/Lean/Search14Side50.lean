import Search14Placement
/-! Four-contact certificates and two sharp bounds on the same two planes. -/
namespace Five.Search14.Side50
open Tetra FourVertex Vertex13 Box7 Box7.Pack Cells Atlas
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def a : Fin 3 → ℚ := ![(32/33),(4/33),(-7/33)]
def b : Fin 3 → ℚ := ![(-8/33),(61/165),(-148/165)]
def c : Fin 3 → ℚ := ![(-88/153),(121/153),(-32/153)]
def d : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
def q : Node := ![510000000000,850000000000,490000000000,280000000000,650000000000,500000000000,290000000000,-680000000000]
def host : Shadow := ![(0,0),(32/33,-8/33),(493/825,629/3300),(49/132,-2468/4125),(548/825,9833/16500)]
theorem host_frame : orthoQ a b ∧ ∀ i, host i = shotQ a b (gridQ N q i) := by decide +kernel

def up : Shadow := ![(0,0),(-88/153,-89/153),(341/900,-707/900),(-751/3825,-2509/3060),(257/3060,-509/7650)]
def upData : VecQ := ![(984742462227062400/982688543735378317),(58955530319539200/982688543735378317),(6739918181362601088/10809573981089161487),(30234313630172653512/54047869905445807435)]
def upMax : ℚ := 973193471468275523544472233830400000/965676773988758543313825531113752489
def upAxis : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
theorem upFrame : orthoQ c upAxis ∧ ∀ i, up i = shotQ c upAxis (gridQ N q i) := by decide +kernel
theorem upFit : inside host up upData ∧ sqQ upData=upMax := by decide +kernel
def up0 : Ray := ⟨(-1458538821259/150),(13137905284243/7650),(8186903616)⟩
theorem up0Ok : necessary host up up0 := combine
  (a:=⟨(4772761600),(-8026400000),(0),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(1),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(2),(0)⟩) (by decide +kernel)
def up1 : Ray := ⟨(-8070728011799/850),(-5218337861681/2550),(8296680384)⟩
theorem up1Ok : necessary host up up1 := combine
  (a:=⟨(-8023961600),(-4978400000),(4),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def up2 : Ray := ⟨(-1372846321141/150),(-22937832039443/7650),(8296680384)⟩
theorem up2Ok : necessary host up up2 := combine
  (a:=⟨(-8023961600),(-4978400000),(0),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def up3 : Ray := ⟨(-19889383641403/2550),(-43417043835757/7650),(8186903616)⟩
theorem up3Ok : necessary host up up3 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(1),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(2),(0)⟩) (by decide +kernel)
def up4 : Ray := ⟨(-18526598083759/2550),(-24342347710691/3825),(8186903616)⟩
theorem up4Ok : necessary host up up4 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(3),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(2),(0)⟩) (by decide +kernel)
def up5 : Ray := ⟨(-67402778911/2550),(-68400317539819/7650),(8186903616)⟩
theorem up5Ok : necessary host up up5 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(3),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(4),(0)⟩) (by decide +kernel)
def up6 : Ray := ⟨(1337735762824/1275),(-70853180803237/7650),(8186903616)⟩
theorem up6Ok : necessary host up up6 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(4),(0)⟩) (by decide +kernel)
def up7 : Ray := ⟨(5338261591003/2550),(-69485471662343/7650),(8186903616)⟩
theorem up7Ok : necessary host up up7 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(0),(0)⟩) (by decide +kernel)
def up8 : Ray := ⟨(21377680709797/2550),(-52709135662457/7650),(8296680384)⟩
theorem up8Ok : necessary host up up8 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(2),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(0),(0)⟩) (by decide +kernel)
def up9 : Ray := ⟨(1242469727659/150),(-1079288998679/450),(8186903616)⟩
theorem up9Ok : necessary host up up9 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(0),(0)⟩) (by decide +kernel)
def up10 : Ray := ⟨(246686013983/30),(-3388653819953/3825),(8186903616)⟩
theorem up10Ok : necessary host up up10 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(4),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(0),(0)⟩) (by decide +kernel)
def up11 : Ray := ⟨(3947141891951/510),(27493824586697/3825),(8186903616)⟩
theorem up11Ok : necessary host up up11 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(4),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def up12 : Ray := ⟨(389137967408/51),(1126951327562/153),(8186903616)⟩
theorem up12Ok : necessary host up up12 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(0),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def up13 : Ray := ⟨(39214134992/51),(1512939354038/153),(8296680384)⟩
theorem up13Ok : necessary host up up13 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(0),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(1),(0)⟩) (by decide +kernel)
def up14 : Ray := ⟨(-161146212778/1275),(2947645796011/306),(8296680384)⟩
theorem up14Ok : necessary host up up14 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(0),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(3),(0)⟩) (by decide +kernel)
def up15 : Ray := ⟨(-9608011077178/1275),(1875695908543/306),(8296680384)⟩
theorem up15Ok : necessary host up up15 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(3),(0)⟩) (by decide +kernel)
def up16 : Ray := ⟨(-414084446247/50),(4412450843973/850),(8296680384)⟩
theorem up16Ok : necessary host up up16 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def upT : List Ray := [up1,up2,up3,up4,up5,up6,up7,up8,up9,up10,up11,up12,up13,up14,up15,up16]
theorem upCap : cycle upMax up0 up0 upT = true := by decide +kernel
theorem upUpper (z : Vec) (g : Panel13.fits (castP host) (castP up) z) :
    sqr z ≤ (upMax:ℝ) := by
  refine roof upCap (by decide +kernel) ?_ z g
  simp only [upT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨up0Ok,up1Ok,up2Ok,up3Ok,up4Ok,up5Ok,up6Ok,up7Ok,up8Ok,up9Ok,up10Ok,up11Ok,up12Ok,up13Ok,up14Ok,up15Ok,up16Ok,fun _ => trivial⟩
#print axioms upUpper

def down : Shadow := ![(0,0),(-88/153,89/153),(341/900,707/900),(-751/3825,2509/3060),(257/3060,509/7650)]
def downData : VecQ := ![(-3936659933184681600/4315168279947941693),(-1807106591783347200/4315168279947941693),(97255695551532466720/142400553238282075869),(387707845750780215136/712002766191410379345)]
def downMax : ℚ := 18762925663608446857135196129126400000/18620677284268877689848906147327706249
def downAxis : Fin 3 → ℚ := ![(89/153),(88/153),(88/153)]
theorem downFrame : orthoQ c downAxis ∧ ∀ i, down i = shotQ c downAxis (gridQ N q i) := by decide +kernel
theorem downFit : inside host down downData ∧ sqQ downData=downMax := by decide +kernel
def down0 : Ray := ⟨(-1059148933085/102),(1193779474767/425),(8296680384)⟩
theorem down0Ok : necessary host down down0 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(4),(0)⟩) (by decide +kernel)
def down1 : Ray := ⟨(-710394380093/102),(-1971796741383/425),(8296680384)⟩
theorem down1Ok : necessary host down down1 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(0),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(4),(0)⟩) (by decide +kernel)
def down2 : Ray := ⟨(-313043509287/50),(-304762480449/50),(8296680384)⟩
theorem down2Ok : necessary host down down2 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(0),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def down3 : Ray := ⟨(-31628337447089/7650),(-490777711551/50),(8186903616)⟩
theorem down3Ok : necessary host down down3 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(0),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(2),(0)⟩) (by decide +kernel)
def down4 : Ray := ⟨(18431041616689/7650),(-7827793754833/850),(8296680384)⟩
theorem down4Ok : necessary host down down4 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(0),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def down5 : Ray := ⟨(13112436777032/3825),(-7540259203267/850),(8296680384)⟩
theorem down5Ok : necessary host down down5 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(4),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(2),(0)⟩) (by decide +kernel)
def down6 : Ray := ⟨(3638480860523/850),(-6823647664589/850),(8296680384)⟩
theorem down6Ok : necessary host down down6 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(4),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(3),(0)⟩) (by decide +kernel)
def down7 : Ray := ⟨(8094239192027/850),(-965110024261/425),(8296680384)⟩
theorem down7Ok : necessary host down down7 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(2),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(3),(0)⟩) (by decide +kernel)
def down8 : Ray := ⟨(8228027599479/850),(-1150190264667/850),(8296680384)⟩
theorem down8Ok : necessary host down down8 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9413384166),(3429730080),(2),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(1),(0)⟩) (by decide +kernel)
def down9 : Ray := ⟨(71114303435089/7650),(1340541115867/850),(8186903616)⟩
theorem down9Ok : necessary host down down9 := combine
  (a:=⟨(4772761600),(-8026400000),(0),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def down10 : Ray := ⟨(70095365163089/7650),(2183463077467/850),(8186903616)⟩
theorem down10Ok : necessary host down down10 := combine
  (a:=⟨(4772761600),(-8026400000),(4),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def down11 : Ray := ⟨(60900697355311/7650),(5251097415333/850),(8296680384)⟩
theorem down11Ok : necessary host down down11 := combine
  (a:=⟨(-8023961600),(-4978400000),(0),(0)⟩) (b:=⟨(9413384166),(3429730080),(2),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(1),(0)⟩) (by decide +kernel)
def down12 : Ray := ⟨(36713502132689/7650),(7112366808667/850),(8186903616)⟩
theorem down12Ok : necessary host down down12 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(2),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def down13 : Ray := ⟨(14417803254466/3825),(1498373015389/170),(8186903616)⟩
theorem down13Ok : necessary host down down13 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(3),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(1),(0)⟩) (by decide +kernel)
def down14 : Ray := ⟨(-16483594608334/3825),(1431713408929/170),(8186903616)⟩
theorem down14Ok : necessary host down down14 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(3),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(0),(0)⟩) (by decide +kernel)
def down15 : Ray := ⟨(-789719319760/153),(140053599610/17),(8186903616)⟩
theorem down15Ok : necessary host down down15 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1830078234),(666781920),(1),(1612977216)⟩) (c:=⟨(-6602839834),(7359618080),(0),(0)⟩) (by decide +kernel)
def down16 : Ray := ⟨(-1586634779440/153),(51533926790/17),(8296680384)⟩
theorem down16Ok : necessary host down down16 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9413384166),(3429730080),(1),(8296680384)⟩) (c:=⟨(-1389422566),(1548669920),(0),(0)⟩) (by decide +kernel)
def downT : List Ray := [down1,down2,down3,down4,down5,down6,down7,down8,down9,down10,down11,down12,down13,down14,down15,down16]
theorem downCap : cycle downMax down0 down0 downT = true := by decide +kernel
theorem downUpper (z : Vec) (g : Panel13.fits (castP host) (castP down) z) :
    sqr z ≤ (downMax:ℝ) := by
  refine roof downCap (by decide +kernel) ?_ z g
  simp only [downT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨down0Ok,down1Ok,down2Ok,down3Ok,down4Ok,down5Ok,down6Ok,down7Ok,down8Ok,down9Ok,down10Ok,down11Ok,down12Ok,down13Ok,down14Ok,down15Ok,down16Ok,fun _ => trivial⟩
#print axioms downUpper
end Five.Search14.Side50
