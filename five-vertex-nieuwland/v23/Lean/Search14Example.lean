import Search14Placement
/-! Four-contact certificates and two sharp bounds on the same two planes. -/
namespace Five.Search14.Example
open Tetra FourVertex Vertex13 Box7 Box7.Pack Cells Atlas
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def a : Fin 3 → ℚ := ![(32/33),(4/33),(-7/33)]
def b : Fin 3 → ℚ := ![(-8/33),(61/165),(-148/165)]
def c : Fin 3 → ℚ := ![(-88/153),(121/153),(-32/153)]
def d : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
def q : Node := ![510000000000,850000000000,490000000000,280000000000,650000000000,490000000000,290000000000,-680000000000]
def host : Shadow := ![(0,0),(32/33,-8/33),(493/825,629/3300),(49/132,-2468/4125),(36/55,3291/5500)]
theorem host_frame : orthoQ a b ∧ ∀ i, host i = shotQ a b (gridQ N q i) := by decide +kernel

def up : Shadow := ![(0,0),(-88/153,-89/153),(341/900,-707/900),(-751/3825,-2509/3060),(1373/15300,-929/15300)]
def upData : VecQ := ![(496948599917105125/493863499478338031),(22409826612147825/493863499478338031),(3300443649756987600/5432498494261718341),(3017155569819512831/5432498494261718341)]
def upMax : ℚ := 247460111288357544713803419953496250/243901156116990388617668209900956961
def upAxis : Fin 3 → ℚ := ![(-89/153),(-88/153),(-88/153)]
theorem upFrame : orthoQ c upAxis ∧ ∀ i, up i = shotQ c upAxis (gridQ N q i) := by decide +kernel
theorem upFit : inside host up upData ∧ sqQ upData=upMax := by decide +kernel
def up0 : Ray := ⟨(-4992887823503/2550),(2724388844743/7650),(1650528576)⟩
theorem up0Ok : necessary host up up0 := combine
  (a:=⟨(954552320),(-1605280000),(0),(1314785280)⟩) (b:=⟨(382034674),(143197600),(1),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(2),(0)⟩) (by decide +kernel)
def up1 : Ray := ⟨(-1616395260539/850),(-1018480761581/2550),(1646188224)⟩
theorem up1Ok : necessary host up up1 := combine
  (a:=⟨(-1604792320),(-995680000),(4),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def up2 : Ray := ⟨(-4636120259057/2550),(-4484402637383/7650),(1646188224)⟩
theorem up2Ok : necessary host up up2 := combine
  (a:=⟨(-1604792320),(-995680000),(0),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def up3 : Ray := ⟨(-1337244186501/850),(-954066775473/850),(1650528576)⟩
theorem up3Ok : necessary host up up3 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(1),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(2),(0)⟩) (by decide +kernel)
def up4 : Ray := ⟨(-1243226535473/850),(-538769212079/425),(1650528576)⟩
theorem up4Ok : necessary host up up4 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(3),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(2),(0)⟩) (by decide +kernel)
def up5 : Ray := ⟨(-13917942281/850),(-770838579464/425),(1650528576)⟩
theorem up5Ok : necessary host up up5 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(3),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(4),(0)⟩) (by decide +kernel)
def up6 : Ray := ⟨(265590511868/1275),(-1440476034989/765),(1650528576)⟩
theorem up6Ok : necessary host up up6 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(2),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(4),(0)⟩) (by decide +kernel)
def up7 : Ray := ⟨(1063415772463/2550),(-14021885441003/7650),(1650528576)⟩
theorem up7Ok : necessary host up up7 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(2),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(0),(0)⟩) (by decide +kernel)
def up8 : Ray := ⟨(4233953526097/2550),(-10531501022357/7650),(1646188224)⟩
theorem up8Ok : necessary host up up8 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(2),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(0),(0)⟩) (by decide +kernel)
def up9 : Ray := ⟨(82748245653/50),(-24799828131/50),(1650528576)⟩
theorem up9Ok : necessary host up up9 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(2),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(0),(0)⟩) (by decide +kernel)
def up10 : Ray := ⟨(4203150526007/2550),(-1359238345513/7650),(1650528576)⟩
theorem up10Ok : necessary host up up10 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(4),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(0),(0)⟩) (by decide +kernel)
def up11 : Ray := ⟨(1383517172291/850),(469416457571/2550),(1646188224)⟩
theorem up11Ok : necessary host up up11 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(4),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(0),(0)⟩) (by decide +kernel)
def up12 : Ray := ⟨(1369567369891/850),(1298058368471/2550),(1646188224)⟩
theorem up12Ok : necessary host up up12 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(4),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(1),(0)⟩) (by decide +kernel)
def up13 : Ray := ⟨(3994722557207/2550),(11021736337787/7650),(1650528576)⟩
theorem up13Ok : necessary host up up13 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(4),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(1),(0)⟩) (by decide +kernel)
def up14 : Ray := ⟨(392947205104/255),(1129749659626/765),(1650528576)⟩
theorem up14Ok : necessary host up up14 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(0),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(1),(0)⟩) (by decide +kernel)
def up15 : Ray := ⟨(40216673296/255),(1501590365974/765),(1646188224)⟩
theorem up15Ok : necessary host up up15 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(0),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(1),(0)⟩) (by decide +kernel)
def up16 : Ray := ⟨(-17708873458/1275),(586170040927/306),(1646188224)⟩
theorem up16Ok : necessary host up up16 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(0),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(3),(0)⟩) (by decide +kernel)
def up17 : Ray := ⟨(-1912094537858/1275),(376319658659/306),(1646188224)⟩
theorem up17Ok : necessary host up up17 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(3),(0)⟩) (by decide +kernel)
def up18 : Ray := ⟨(-4192104118897/2550),(8045575289657/7650),(1646188224)⟩
theorem up18Ok : necessary host up up18 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def upT : List Ray := [up1,up2,up3,up4,up5,up6,up7,up8,up9,up10,up11,up12,up13,up14,up15,up16,up17,up18]
theorem upCap : cycle upMax up0 up0 upT = true := by decide +kernel
theorem upUpper (z : Vec) (g : Panel13.fits (castP host) (castP up) z) :
    sqr z ≤ (upMax:ℝ) := by
  refine roof upCap (by decide +kernel) ?_ z g
  simp only [upT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨up0Ok,up1Ok,up2Ok,up3Ok,up4Ok,up5Ok,up6Ok,up7Ok,up8Ok,up9Ok,up10Ok,up11Ok,up12Ok,up13Ok,up14Ok,up15Ok,up16Ok,up17Ok,up18Ok,fun _ => trivial⟩
#print axioms upUpper

def down : Shadow := ![(0,0),(-88/153,89/153),(341/900,707/900),(-751/3825,2509/3060),(1373/15300,929/15300)]
def downData : VecQ := ![(-789321161324649600/868468373925234193),(-353557551654323200/868468373925234193),(58161060926893741280/85978369018598185107),(1160480177095924038688/2149459225464954627675)]
def downMax : ℚ := 748030838046692937222873812838400000/754237316508340398333414289896361249
def downAxis : Fin 3 → ℚ := ![(89/153),(88/153),(88/153)]
theorem downFrame : orthoQ c downAxis ∧ ∀ i, down i = shotQ c downAxis (gridQ N q i) := by decide +kernel
theorem downFit : inside host down downData ∧ sqQ downData=downMax := by decide +kernel
def down0 : Ray := ⟨(-15800398658459/7650),(482295071357/850),(1646188224)⟩
theorem down0Ok : necessary host down down0 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(4),(0)⟩) (by decide +kernel)
def down1 : Ray := ⟨(-10682902832059/7650),(-787134514943/850),(1646188224)⟩
theorem down1Ok : necessary host down down1 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(0),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(4),(0)⟩) (by decide +kernel)
def down2 : Ray := ⟨(-567571255523/450),(-60272403069/50),(1646188224)⟩
theorem down2Ok : necessary host down down2 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(0),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def down3 : Ray := ⟨(-6431239427309/7650),(-98598297731/50),(1650528576)⟩
theorem down3Ok : necessary host down down3 := combine
  (a:=⟨(954552320),(-1605280000),(1),(1314785280)⟩) (b:=⟨(382034674),(143197600),(0),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(2),(0)⟩) (by decide +kernel)
def down4 : Ray := ⟨(3616628363629/7650),(-1553997169613/850),(1646188224)⟩
theorem down4Ok : necessary host down down4 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(0),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def down5 : Ray := ⟨(871447497308/1275),(-151087701627/85),(1646188224)⟩
theorem down5Ok : necessary host down down5 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(4),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(2),(0)⟩) (by decide +kernel)
def down6 : Ray := ⟨(2162281872997/2550),(-687591026536/425),(1646188224)⟩
theorem down6Ok : necessary host down down6 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(4),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(3),(0)⟩) (by decide +kernel)
def down7 : Ray := ⟨(14523500342663/7650),(-196835677121/425),(1646188224)⟩
theorem down7Ok : necessary host down down7 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(2),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(3),(0)⟩) (by decide +kernel)
def down8 : Ray := ⟨(14766207170291/7650),(-244798734127/850),(1646188224)⟩
theorem down8Ok : necessary host down down8 := combine
  (a:=⟨(-1604792320),(-995680000),(1),(0)⟩) (b:=⟨(1873160206),(702114400),(2),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(1),(0)⟩) (by decide +kernel)
def down9 : Ray := ⟨(14264770541069/7650),(434615982127/850),(1650528576)⟩
theorem down9Ok : necessary host down down9 := combine
  (a:=⟨(954552320),(-1605280000),(4),(1314785280)⟩) (b:=⟨(382034674),(143197600),(2),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(1),(0)⟩) (by decide +kernel)
def down10 : Ray := ⟨(12135896962291/7650),(1035458801873/850),(1646188224)⟩
theorem down10Ok : necessary host down down10 := combine
  (a:=⟨(-1604792320),(-995680000),(0),(0)⟩) (b:=⟨(1873160206),(702114400),(2),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(1),(0)⟩) (by decide +kernel)
def down11 : Ray := ⟨(830551408101/850),(1417268423727/850),(1650528576)⟩
theorem down11Ok : necessary host down down11 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(2),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(1),(0)⟩) (by decide +kernel)
def down12 : Ray := ⟨(2915740029386/3825),(299689599369/170),(1650528576)⟩
theorem down12Ok : necessary host down down12 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(3),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(1),(0)⟩) (by decide +kernel)
def down13 : Ray := ⟨(-3277884697414/3825),(288904034109/170),(1650528576)⟩
theorem down13Ok : necessary host down down13 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(3),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(0),(0)⟩) (by decide +kernel)
def down14 : Ray := ⟨(-792388350608/765),(141326777626/85),(1650528576)⟩
theorem down14Ok : necessary host down down14 := combine
  (a:=⟨(954552320),(-1605280000),(2),(1314785280)⟩) (b:=⟨(382034674),(143197600),(1),(335743296)⟩) (c:=⟨(-1336586994),(1462082400),(0),(0)⟩) (by decide +kernel)
def down15 : Ray := ⟨(-1575252532592/765),(51853836774/85),(1646188224)⟩
theorem down15Ok : necessary host down down15 := combine
  (a:=⟨(-1604792320),(-995680000),(2),(0)⟩) (b:=⟨(1873160206),(702114400),(1),(1646188224)⟩) (c:=⟨(-268367886),(293565600),(0),(0)⟩) (by decide +kernel)
def downT : List Ray := [down1,down2,down3,down4,down5,down6,down7,down8,down9,down10,down11,down12,down13,down14,down15]
theorem downCap : cycle downMax down0 down0 downT = true := by decide +kernel
theorem downUpper (z : Vec) (g : Panel13.fits (castP host) (castP down) z) :
    sqr z ≤ (downMax:ℝ) := by
  refine roof downCap (by decide +kernel) ?_ z g
  simp only [downT,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨down0Ok,down1Ok,down2Ok,down3Ok,down4Ok,down5Ok,down6Ok,down7Ok,down8Ok,down9Ok,down10Ok,down11Ok,down12Ok,down13Ok,down14Ok,down15Ok,fun _ => trivial⟩
#print axioms downUpper
end Five.Search14.Example
