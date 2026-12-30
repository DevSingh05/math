import Search14Placement
/-! Four-contact certificates and two sharp bounds on the same two planes. -/
namespace Five.Search14.Side51
open Tetra FourVertex Vertex13 Box7 Box7.Pack Cells Atlas
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def a : Fin 3 → ℚ := ![(32/33),(4/33),(-7/33)]
def b : Fin 3 → ℚ := ![(-8/33),(61/165),(-148/165)]
def c : Fin 3 → ℚ := ![(-88/153),(121/153),(-32/153)]
def d : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
def q : Node := ![510000000000,850000000000,490000000000,280000000000,650000000000,510000000000,290000000000,-680000000000]
def host : Shadow := ![(0,0),(32/33,-8/33),(493/825,629/3300),(49/132,-2468/4125),(556/825,9793/16500)]
theorem host_frame : orthoQ a b ∧ ∀ i, host i = shotQ a b (gridQ N q i) := by decide +kernel

def up : Shadow := ![(0,0),(-88/153,-89/153),(341/900,-707/900),(-751/3825,-2509/3060),(133/1700,-123/1700)]
def upData : VecQ := ![(12771476653108790400/12808344340421272817),(882864770568883200/12808344340421272817),(270165578801463912064/422675363233902002961),(1189627478958064789048/2113376816169510014805)]
def upMax : ℚ := 163890066104014557287726253846374400000/164053684742801650202613082346343115489
def upAxis : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
theorem upFrame : orthoQ c upAxis ∧ ∀ i, up i = shotQ c upAxis (gridQ N q i) := by decide +kernel
theorem upFit : inside host up upData ∧ sqQ upData=upMax := by decide +kernel
def up0 : Ray := ⟨(-24626033291051/2550),(12667132174531/7650),(8121164352)⟩
theorem up0Ok : necessary host up up0 := combine
  (a:=⟨(4772761600),(-8026400000),(0),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(1),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(2),(0)⟩) (by decide +kernel)
def up1 : Ray := ⟨(-24178286676949/2550),(-16046081576131/7650),(8362419648)⟩
theorem up1Ok : necessary host up up1 := combine
  (a:=⟨(-8023961600),(-4978400000),(4),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def up2 : Ray := ⟨(-23496021137749/2550),(-23466916721731/7650),(8362419648)⟩
theorem up2Ok : necessary host up up2 := combine
  (a:=⟨(-8023961600),(-4978400000),(0),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def up3 : Ray := ⟨(-19720256971051/2550),(-43887816945469/7650),(8121164352)⟩
theorem up3Ok : necessary host up up3 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(1),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(2),(0)⟩) (by decide +kernel)
def up4 : Ray := ⟨(-18405582132223/2550),(-24436341202307/3825),(8121164352)⟩
theorem up4Ok : necessary host up up4 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(3),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(2),(0)⟩) (by decide +kernel)
def up5 : Ray := ⟨(66563051017/2550),(-33713401960531/3825),(8121164352)⟩
theorem up5Ok : necessary host up up5 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(3),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(4),(0)⟩) (by decide +kernel)
def up6 : Ray := ⟨(268842140404/255),(-34845840100624/3825),(8121164352)⟩
theorem up6Ok : necessary host up up6 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(4),(0)⟩) (by decide +kernel)
def up7 : Ray := ⟨(5356404741451/2550),(-68869109565431/7650),(8121164352)⟩
theorem up7Ok : necessary host up up7 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(0),(0)⟩) (by decide +kernel)
def up8 : Ray := ⟨(21588633367349/2550),(-52753172767369/7650),(8362419648)⟩
theorem up8Ok : necessary host up up8 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(2),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(0),(0)⟩) (by decide +kernel)
def up9 : Ray := ⟨(1243536971803/150),(-1043032404743/450),(8121164352)⟩
theorem up9Ok : necessary host up up9 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(0),(0)⟩) (by decide +kernel)
def up10 : Ray := ⟨(20924446697411/2550),(-6756896653783/7650),(8121164352)⟩
theorem up10Ok : necessary host up up10 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(4),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(0),(0)⟩) (by decide +kernel)
def up11 : Ray := ⟨(19504575147811/2550),(54862471172317/7650),(8121164352)⟩
theorem up11Ok : necessary host up up11 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(4),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def up12 : Ray := ⟨(385392570992/51),(1124039547818/153),(8121164352)⟩
theorem up12Ok : necessary host up up12 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(0),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def up13 : Ray := ⟨(38147755408/51),(1524401789782/153),(8362419648)⟩
theorem up13Ok : necessary host up up13 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(0),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(1),(0)⟩) (by decide +kernel)
def up14 : Ray := ⟨(-235659845786/1275),(14822184117991/1530),(8362419648)⟩
theorem up14Ok : necessary host up up14 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(0),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(3),(0)⟩) (by decide +kernel)
def up15 : Ray := ⟨(-9655865220586/1275),(549871195483/90),(8362419648)⟩
theorem up15Ok : necessary host up up15 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(3),(0)⟩) (by decide +kernel)
def up16 : Ray := ⟨(-21275940436949/2550),(39182972913469/7650),(8362419648)⟩
theorem up16Ok : necessary host up up16 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def upT : List Ray := [up1,up2,up3,up4,up5,up6,up7,up8,up9,up10,up11,up12,up13,up14,up15,up16]
theorem upCap : cycle upMax up0 up0 upT = true := by decide +kernel
theorem upUpper (z : Vec) (g : Panel13.fits (castP host) (castP up) z) :
    sqr z ≤ (upMax:ℝ) := by
  refine roof upCap (by decide +kernel) ?_ z g
  simp only [upT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨up0Ok,up1Ok,up2Ok,up3Ok,up4Ok,up5Ok,up6Ok,up7Ok,up8Ok,up9Ok,up10Ok,up11Ok,up12Ok,up13Ok,up14Ok,up15Ok,up16Ok,fun _ => trivial⟩
#print axioms upUpper

def down : Shadow := ![(0,0),(-88/153,89/153),(341/900,707/900),(-751/3825,2509/3060),(133/1700,123/1700)]
def downData : VecQ := ![(-11778170790189513600/12862183257968838383),(-5540474308232371200/12862183257968838383),(97564687168828382240/141484015837657222213),(388589539931421082976/707420079188286111065)]
def downMax : ℚ := 169422162723056443386783658979174400000/165435758161573881707061754674374054689
def downAxis : Fin 3 → ℚ := ![(89/153),(88/153),(88/153)]
theorem downFrame : orthoQ c downAxis ∧ ∀ i, down i = shotQ c downAxis (gridQ N q i) := by decide +kernel
theorem downFit : inside host down downData ∧ sqQ downData=downMax := by decide +kernel
def down0 : Ray := ⟨(-1598132630768/153),(51192880166/17),(8362419648)⟩
theorem down0Ok : necessary host down down0 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(0),(0)⟩) (by decide +kernel)
def down1 : Ray := ⟨(-79863531447607/7650),(2362817407147/850),(8362419648)⟩
theorem down1Ok : necessary host down down1 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(1),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(4),(0)⟩) (by decide +kernel)
def down2 : Ray := ⟨(-53132047406807/7650),(-3951282693953/850),(8362419648)⟩
theorem down2Ok : necessary host down down2 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(0),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(4),(0)⟩) (by decide +kernel)
def down3 : Ray := ⟨(-2796243399631/450),(-308178690193/50),(8362419648)⟩
theorem down3Ok : necessary host down down3 := combine
  (a:=⟨(-8023961600),(-4978400000),(2),(0)⟩) (b:=⟨(9460535942),(3347162720),(0),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def down4 : Ray := ⟨(-31112097086273/7650),(-488548189807/50),(8121164352)⟩
theorem down4Ok : necessary host down down4 := combine
  (a:=⟨(4772761600),(-8026400000),(1),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(0),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(2),(0)⟩) (by decide +kernel)
def down5 : Ray := ⟨(18790560743873/7650),(-7885869320481/850),(8362419648)⟩
theorem down5Ok : necessary host down down5 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(0),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def down6 : Ray := ⟨(2630534607068/765),(-3763316340464/425),(8362419648)⟩
theorem down6Ok : necessary host down down6 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(4),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(2),(0)⟩) (by decide +kernel)
def down7 : Ray := ⟨(33056006867291/7650),(-3385514084981/425),(8362419648)⟩
theorem down7Ok : necessary host down down7 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(4),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(3),(0)⟩) (by decide +kernel)
def down8 : Ray := ⟨(73077359334211/7650),(-945613538117/425),(8362419648)⟩
theorem down8Ok : necessary host down down8 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(2),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(3),(0)⟩) (by decide +kernel)
def down9 : Ray := ⟨(74267621834527/7650),(-1075062367819/850),(8362419648)⟩
theorem down9Ok : necessary host down down9 := combine
  (a:=⟨(-8023961600),(-4978400000),(1),(0)⟩) (b:=⟨(9460535942),(3347162720),(2),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(1),(0)⟩) (by decide +kernel)
def down10 : Ray := ⟨(70458831307873/7650),(1365241315019/850),(8121164352)⟩
theorem down10Ok : necessary host down down10 := combine
  (a:=⟨(4772761600),(-8026400000),(0),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def down11 : Ray := ⟨(4051336277969/450),(2192521753419/850),(8121164352)⟩
theorem down11Ok : necessary host down down11 := combine
  (a:=⟨(4772761600),(-8026400000),(4),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def down12 : Ray := ⟨(61116070794527/7650),(5326225312181/850),(8362419648)⟩
theorem down12Ok : necessary host down down12 := combine
  (a:=⟨(-8023961600),(-4978400000),(0),(0)⟩) (b:=⟨(9460535942),(3347162720),(2),(8362419648)⟩) (c:=⟨(-1436574342),(1631237280),(1),(0)⟩) (by decide +kernel)
def down13 : Ray := ⟨(36058030005473/7650),(7137067007819/850),(8121164352)⟩
theorem down13Ok : necessary host down down13 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(2),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def down14 : Ray := ⟨(14259103709842/3825),(1498204385677/170),(8121164352)⟩
theorem down14Ok : necessary host down down14 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(3),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(1),(0)⟩) (by decide +kernel)
def down15 : Ray := ⟨(-16572678269758/3825),(1419024365457/170),(8121164352)⟩
theorem down15Ok : necessary host down down15 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(3),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(0),(0)⟩) (by decide +kernel)
def down16 : Ray := ⟨(-786934684432/153),(138801558234/17),(8121164352)⟩
theorem down16Ok : necessary host down down16 := combine
  (a:=⟨(4772761600),(-8026400000),(2),(6573926400)⟩) (b:=⟨(1750414458),(619301280),(1),(1547237952)⟩) (c:=⟨(-6523176058),(7407098720),(0),(0)⟩) (by decide +kernel)
def downT : List Ray := [down1,down2,down3,down4,down5,down6,down7,down8,down9,down10,down11,down12,down13,down14,down15,down16]
theorem downCap : cycle downMax down0 down0 downT = true := by decide +kernel
theorem downUpper (z : Vec) (g : Panel13.fits (castP host) (castP down) z) :
    sqr z ≤ (downMax:ℝ) := by
  refine roof downCap (by decide +kernel) ?_ z g
  simp only [downT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨down0Ok,down1Ok,down2Ok,down3Ok,down4Ok,down5Ok,down6Ok,down7Ok,down8Ok,down9Ok,down10Ok,down11Ok,down12Ok,down13Ok,down14Ok,down15Ok,down16Ok,fun _ => trivial⟩
#print axioms downUpper
end Five.Search14.Side51
