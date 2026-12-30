"""Larger final selector segment. Run with assertions enabled."""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
T = 10**7
M = [
    (38125101, 26822812120228470, 3),
    (38187234, 28115239278830329, 3),
    (38235130, 29401947160632563, 3),
    (38277307, 30682548170360284, 3),
    (38316150, 31956687661332295, 3),
    (38352776, 33224038543873035, 3),
    (38387816, 34484300087181894, 3),
    (38421669, 35737196122137198, 3),
    (38454601, 36982473843165527, 3),
    (38486802, 38219905006372394, 3),
    (38518414, 39449280537954190, 3),
    (38549541, 40670414128590219, 3),
    (38580266, 41883138639050660, 3),
    (38610654, 43087306699261908, 3),
    (38640758, 44282789510175893, 3),
    (38670620, 45469477442835422, 3),
    (38700276, 46647278241178157, 3),
    (38729755, 47816117022036614, 3),
    (38759081, 48975936275138168, 3),
    (38788276, 50126693466843689, 3),
    (38817357, 51268363436408903, 3),
    (38846340, 52400936598788372, 3),
    (38875236, 53524416548374136, 3),
    (38904059, 54638823054322408, 3),
    (38932818, 55744189664292223, 3),
    (38961522, 56840563105380087, 3),
    (38990177, 57928003284119989, 3),
    (39018792, 59006583286483389, 3),
    (39047371, 60076388778813888, 3),
    (39075921, 61137515611565863, 3),
    (39104446, 62190073413696507, 3),
    (39132949, 63234180201077774, 3),
    (38276768, 48257900775872198, 4),
    (38299095, 49029490680580213, 4),
    (38321476, 49795050356849016, 4),
    (38343908, 50554698556006965, 4),
    (38366392, 51308561676248257, 4),
    (38388924, 52056771963370381, 4),
    (38411506, 52799467960589754, 4),
    (38434134, 53536793159094805, 4),
    (38456810, 54268898247124171, 4),
    (38479532, 54995937961257225, 4),
    (38502299, 55718071986045356, 4),
    (38525111, 56435465853643244, 4),
    (38547968, 57148289144546306, 4),
    (38570868, 57856715037775063, 4),
    (38593812, 58560921660322051, 4),
    (38616798, 59261091637336182, 4),
    (38639828, 59957409843044557, 4),
    (38662901, 60650066099646292, 4),
    (38686016, 61339252478418691, 4),
    (38709173, 62025165098979798, 4),
    (38732374, 62708003229657121, 4),
    (38755616, 63387968837671994, 4),
    (38778902, 64065265689508302, 4),
    (38802230, 64740102499621946, 4),
    (38825601, 65412688432284462, 4),
    (38849016, 66083236700108128, 4),
    (38872474, 66751961865152133, 4),
    (38895976, 67419081188369496, 4),
    (38919522, 68084814179791419, 4),
    (38943114, 68749382598527298, 4),
    (38966750, 69413010452764714, 4),
    (38990433, 70075923999769438, 4),
    (39014162, 70738350846254154, 4),
    (39037938, 71400521297825373, 4),
    (39061762, 72062667459352154, 4),
    (39085635, 72725023684781749, 4),
    (39109557, 73387826577139596, 4),
    (38177447, 59309143892975558, 5),
    (38196590, 59841284351128929, 5),
    (38215796, 60374360060162666, 5),
    (38235066, 60908567004852931, 5),
    (38254399, 61444101890508151, 5),
    (38273797, 61981165385364215, 5),
    (38293259, 62519957797390877, 5),
    (38312786, 63060683037219218, 5),
    (38332379, 63603546096278717, 5),
    (38352038, 64148753407063383, 5),
    (38371765, 64696515004728554, 5),
    (38391558, 65247042365494096, 5),
    (38411421, 65800548406644406, 5),
    (38431352, 66357250008391341, 5),
    (38451354, 66917364771479022, 5),
    (38471426, 67481114619845165, 5),
    (38491571, 68048722558225880, 5),
    (38511788, 68620415194018605, 5),
    (38532080, 69196422016749840, 5),
    (38552447, 69776975398075147, 5),
    (38572890, 70362310952045278, 5),
    (38593411, 70952667174840050, 5),
    (38614011, 71548286885832871, 5),
    (38634691, 72149415426260076, 5),
    (38655452, 72756303181083860, 5),
    (38676297, 73369203417395476, 5),
    (38697226, 73988374085745903, 5),
    (38718242, 74614076739347448, 5),
    (38739345, 75246579055936669, 5),
    (38760537, 75886151235113058, 5),
    (38781820, 76533070321532622, 5),
    (38803196, 77187617322778832, 5),
    (38824667, 77850079010693278, 5),
    (38846234, 78520747561109540, 5),
    (38977810, 66075767322480373, 6),
    (38999383, 66649746073863732, 6),
    (39021053, 67231333671919013, 6),
    (39042821, 67820794915931934, 6),
    (39064690, 68418400616522737, 6),
    (39086662, 69024427595646186, 6),
    (39108739, 69639158686591566, 6),
    (39130923, 70262883034549413, 6),
    (39153218, 70895897599445140, 6),
    (39175625, 71538505653105411, 6),
    (39198148, 72191018582658493, 6),
    (39220788, 72853755289400808, 6),
    (39243548, 73527042489363658, 6),
    (39266432, 74211216216146851, 6),
    (39289441, 74906620618651806, 6),
    (39312580, 75613609463915174, 6),
    (39335850, 76332546137108843, 6),
    (39359255, 77063803942106664, 6),
    (39382798, 77807767003184629, 6),
    (39406483, 78564829964454142, 6),
    (39430312, 79335399492695655, 6),
    (39454289, 80119893375658486, 6),
    (39478417, 80918742626027900, 6),
    (39502701, 81732391180858389, 6),
    (39527143, 82561295901573668, 6),
    (39551747, 83405928377367029, 6),
    (39576517, 84266774925201348, 6),
    (39601458, 85144337491509258, 6),
    (39626573, 86039133351626425, 6),
    (39651867, 86951697814892082, 6),
    (39677343, 87882582721815400, 6),
    (39703006, 88832359149176021, 6),
    (39728861, 89801616808890608, 6),
    (39754912, 90790965550846473, 6),
    (39875905, 78776977614701324, 7),
    (39902158, 79662089963866693, 7),
    (39928616, 80566125461200423, 7),
    (39955285, 81489684554982204, 7),
    (39982169, 82433389617075818, 7),
    (40009275, 83397885974627221, 7),
    (40036608, 84383841910064537, 7),
    (40064174, 85391950982418731, 7),
    (40091978, 86422932801097161, 7),
    (40120027, 87477534057581657, 7),
    (40148327, 88556529815051113, 7),
    (40176885, 89660725313853120, 7),
    (40205708, 90790957519051074, 7),
    (40234801, 91948095636273221, 7),
    (40264173, 93133043690957838, 7),
    (40293831, 94346742333824867, 7),
    (40323782, 95590170130498509, 7),
    (40354034, 96864345624903374, 7),
    (40384596, 98170329660585150, 7),
    (40415475, 99509227444106752, 7),
    (40446680, 100882190608444475, 7),
    (40478220, 102290419534308658, 7),
    (40510104, 103735166961086951, 7),
    (40542342, 105217739534391428, 7),
    (40574944, 106739500901152807, 7),
    (40607919, 108301875320563720, 7),
    (40641278, 109906351275021968, 7),
    (40675033, 111554483533526679, 7),
    (40709193, 113247898052244157, 7),
    (40743772, 114988295843375670, 7),
    (40778780, 116777456844025227, 7),
    (40814231, 118617244300916398, 7),
    (40850138, 120509610444731730, 7),
    (40970053, 107272543310619497, 8),
    (41006663, 109027844565307034, 8),
    (41043763, 110834845433356346, 8),
    (41081368, 112695613519717559, 8),
    (41119493, 114612319459376565, 8),
    (41158154, 116587243469703783, 8),
    (41197367, 118622782128745984, 8),
    (41237152, 120721454927575060, 8),
    (41277524, 122885913308010460, 8),
    (41318504, 125118946989024889, 8),
    (41360111, 127423495263897358, 8),
    (41402365, 129802654682277251, 8),
    (41445288, 132259689895451247, 8),
    (41488901, 134798045631325550, 8),
    (41533229, 137421357313749747, 8),
    (41578295, 140133465296929643, 8),
    (41624124, 142938427744181737, 8),
    (41670744, 145840536443947476, 8),
    (41718181, 148844332625807522, 8),
    (41766465, 151954625035926620, 8),
    (41815626, 155176508464384594, 8),
    (41865695, 158515385209767124, 8),
    (41916706, 161976986995642658, 8),
    (41968694, 165567399372412985, 8),
    (42021695, 169293088830480540, 8),
    (42150924, 154097475540898078, 9),
    (42205757, 157672517467685175, 9),
    (42261713, 161387508284633037, 9),
    (42318836, 165249838274357747, 9),
    (42377174, 169267390941166512, 9),
    (42436776, 173448582621605215, 9),
    (42497693, 177802406116381361, 9),
    (42559980, 182338478544731169, 9),
    (42623696, 187067094627643441, 9),
    (42688900, 191999283791390047, 9),
    (42755659, 197146874710600876, 9),
    (42824040, 202522564676989245, 9),
    (42894117, 208139998418309473, 9),
    (42965965, 214013853552583837, 9),
    (43039668, 220159934487217842, 9),
    (43115311, 226595279789723034, 9),
    (43192988, 233338277199053045, 9),
    (43272797, 240408795526716263, 9),
    (43354843, 247828328018808353, 9),
    (43508126, 230322065501077423, 10),
    (43594608, 237700954243912516, 10),
    (43683668, 245462747067864633, 10),
    (43775444, 253634308872545237, 10),
    (43870082, 262244894726702283, 10),
    (43967739, 271326408578257884, 10),
    (44068584, 280913695843041382, 10),
    (44172799, 291044873857946708, 10),
    (44280582, 301761706177107314, 10),
    (44392143, 313110027776698981, 10),
    (44507714, 325140229683336702, 10),
    (44627543, 337907811359862385, 10),
    (44751901, 351474012262201505, 10),
    (44881081, 365906537423187229, 10),
    (45015404, 381280390288725083, 10),
    (45155221, 397678835090145943, 10),
    (45300915, 415194507413205260, 10),
    (45452907, 433930705030728966, 10),
    (45611658, 454002888348364136, 10),
    (45777678, 475540433400604510, 10),
    (45951530, 498688684501159358, 10),
    (46133839, 523611369051141179, 10),
    (46325297, 550493446248191924, 10),
    (46526677, 579544483361176216, 10),
    (46738845, 611002672076697450, 10),
    (46962769, 645139628403676152, 10),
    (47199543, 682266152413908407, 10),
    (47450402, 722739177179183980, 10),
    (47709091, 724677976652190378, 10),
    (47968566, 724677976652190378, 10),
    (48228572, 724677976652190378, 10),
    (48489189, 724677976652190378, 10),
    (48750498, 724677976652190378, 10),
    (49012575, 724677976652190378, 10),
    (49241864, 541493916846660433, 10),
]
lists = [(L,435**10*m*S//10**45,(435**10-434**d*435**(10-d))*m*S//10**45)
         for L,m,d in M]
assert len(lists)==len(M)==249
assert all(381*T//100<=L<=493*T//100 and 3<=d<=10 for L,m,d in M)
assert all(1000*L>=434*d*T for L,m,d in M)
assert all(a[2]<=b[2] for a,b in zip(M,M[1:]))
assert sum(raw for L,raw,m in lists)*100<857*S
assert min(m for L,raw,m in lists)>44*S//10**6
def up(a,b):
    return -((-a)//b)

def exp_direct(x):
    # Return enclosing integers in units 1/S.
    if x<=-160*S:
        return 0,1
    assert x<=200*S
    a,den = abs(x),256*S
    lo=hi=b=t=S
    for j in range(1,47):
        b=b*a//(den*j)
        t=up(t*a,den*j)
        lo+=b
        hi+=t
    hi+=2*up(t*a,den*47)
    if x<0:
        lo,hi=S*S//hi,up(S*S,lo)
    for _ in range(8):
        lo,hi=lo*lo//S,up(hi*hi,S)
    return lo,hi


# Every exponent used below is bounded above by 200.
# Cache base-1000 place values for the integer and 18 decimal places.
@lru_cache(None)
def factor(u):
    return exp_direct(u*S//10**18)
def expbox(x):
    if x<=-160*S:
        return 0,1
    assert x<=200*S
    u=x//(S//10**18)
    sign=1 if u>=0 else -1
    u=abs(u)
    lo=hi=S
    scale=sign
    while u:
        u,digit=divmod(u,1000)
        if digit:
            a,b=factor(digit*scale)
            lo,hi=lo*a//S,up(hi*b,S)
        scale*=1000
    # The omitted fraction is in [0,10^-18).
    return lo,hi+up(hi,10**18-1)

def atan(x):
    # 60 alternating terms, add the next for the upper end.
    z=sum(F((-1)**j,x**(2*j+1)*(2*j+1)) for j in range(60))
    return z,z+F(1,121*x**121)

u,v=atan(5)
w,y=atan(239)
pi1,pi2=16*u-4*y,16*v-4*w
c1=isqrt(int(S*S/(2*pi2)))
c2=isqrt(int(S*S/(2*pi1)))+1
assert c2-c1<=3

def cdf(x):
    # Return a lower bound in units 1/S with error at most 10^-14.
    if x<=-8*S:
        return 0
    if x>=8*S:
        return S-S//10**14
    a=abs(x)
    lo=hi=b=t=a
    for j in range(1,201):
        num,den=a*a*(2*j-1),2*S*S*j*(2*j+1)
        b=b*num//den
        t=up(t*num,den)
        if j%2:
            lo-=t
            hi-=b
        else:
            lo+=b
            hi+=t
    lo-=up(t*a*a*401,2*S*S*201*403)
    assert lo>=0
    il,ih=lo*c1//S,up(hi*c2,S)
    assert ih-il<S//10**24
    return (S//2+il) if x>=0 else (S//2-ih)


xi=F(434,435)
s,r=F(116,845),F(837,845)
assert s*s+r*r==1
def lower(x):return F(expbox((S*x)//1)[0],S)
def upper(x):return F(expbox(-((-S*x)//1))[1],S)
def tailupper(x):
    if x>=-6:return F(cdf(-((-S*x)//1)),S)+F(1,10**14)
    return F(2,5)*upper(-x*x/2)/(-x)
def cap(t):
    return sum(F(raw,S)*upper(-F(L,T)*t) for L,raw,m in lists)

def rate(t):
    return tailupper((4*(1-r)+r*t)/s)
groups=[(800,-179),(1300,-268),(2100,-375),(3200,-487),(4700,-610),
        (6700,-743),(9000,-872),(11000,-970),(12500,-1037),(13400,-1076),
        (14100,-1105),(14600,-1125),(14900,-1137),(15060,-1143),
        (15300,-1153),(15500,-1161),(15700,-1168),(15800,-1172),
        (15860,-1175),(None,-1175)]
def check_large():
    assert cap(F('-1.1'))<1100
    assert upper(F('.3'))<F('1.35') and F('.35')*1100-F('.3')*1540 < -75
    assert tailupper(F('-5.1'))+upper(-75)<F(2,10**7)
    assert xi**15401*2/10**7<F(1,2**73)
    assert xi**460<F(7,20)
    n=0
    assert groups[-1][0] is None
    gaps=[]
    for end,u in groups:
        assert end is None or n<end<=15860
        t=F(u,1000)
        val=xi**(end or 15860)
        assert rate(t)<val,(n,float(rate(t)/val))
        A=max(F('3.81')*61,F('.434')*(n+1))-4
        z=sum(F(raw,S)*F(L,T)*upper(-F(L,T)*t) for L,raw,m in lists)/F('4.93')
        slope=A+t-F('4.93')*z
        assert slope>0,(n,float(slope))
        # Bound each concave lower exponent from below by its endpoint minimum.
        def endpoint(i):
            a=F(i,2000)
            ex=(A+t)*a-a*a/2-z*(upper(F('4.93')*a)-1)
            return lower(min(ex,4))
        values=[endpoint(i) for i in range(301)]
        gap=slope*sum(min(x,y) for x,y in zip(values,values[1:]))/2000
        gaps.append(gap)
        assert gap>5,(n,float(gap))
        if end:n=end
    print('Least large-count ratio, lower in hundredths',int(min(gaps)*100))

def powers(x,end=len(M)):
    assert x%T==0
    for L,raw,m in lists[:end]:
        yield expbox(-L*x//T)

def check_balances():
    G=1000

    out=[[0]*61 for _ in lists]
    def prefix(x):
        u=v=y=z=0
        ans=[]
        for (lo,hi),(L,raw,m) in zip(powers(x),lists):
            u+=raw*lo//S
            v+=up(raw*hi,S)
            y+=(raw-m)*lo//S
            z+=up((raw-m)*hi,S)
            ans.append((u,v,y,z,lo,hi))
        return ans
    left=prefix(-8*S//10)

    base=xi**10
    rates=[xi**(10*(j-1)) for j in range(61)]
    for i in range(-8*G//10,2*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        short=expbox(-381*b//100)[0]
        long=expbox(-381*a//100)[1]
        q=rate(F(i+1,G))
        scores=[0,0]+[2*int(S*max(0,min(1,(1-q/rates[j])/(1-base))))-S for j in range(2,61)]
        for idx in range(len(lists)):
            x,y=right[idx][0],left[idx][1]
            u,v=right[idx][2],left[idx][3]
            low=expbox(4*b-b*b//(2*S)-y)[0]*right[idx][4]//S
            high=up(expbox(4*a-a*a//(2*S)-x)[1]*left[idx][5],S)
            lo=0
            poly=[0]*61
            for j in range(60,1,-1):
                lo=scores[j]+(u if lo>=0 else v)*lo//(S*j)
                poly[j]=lo
            l,h=low,high
            acc=out[idx]
            for j in range(2,61):
                l,h=l*short//S,up(h*long,S)
                acc[j]+=poly[j]*(l if poly[j]>=0 else h)//S
        left=right
    assert F('8.57')*upper(-F('3.81')*2)<1
    assert 2*upper(-F('3.36')*2-2)*10**4<F('3.36')
    result=min(min(y[2:]) for y in out)//G
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)
    assert result>20*S//10**5

points=[
    354525457295, 322809103007, 303175689465, 288693445814, 277113804103, 267410877946,
    259026958069, 251623817581, 244980274460, 238943457309, 233403127265, 228277070492,
    223502275908, 219029344229, 214818801660, 210838587390, 207062292093, 203467892550,
    200036823209, 196753282175, 193603703809, 190576351999, 187661002327, 184848690726,
    182131512545, 179502460332, 176955291678, 174484420661, 172084827986, 169751986073,
    167481796199, 165270535432, 163114811563, 161011524649, 158957834008, 156951129780,
    154989008305, 153069250714, 151189804250, 149348765902, 147544368022, 145774965633,
    144039025207, 142335114699, 140661894681, 139018110432, 137402584853, 135814212120,
    134251951972, 132714824567, 131201905832, 129712323261, 128245252097, 126799911868,
    125375563233, 123971505104, 122587072019, 121221631739, 119874583041, 118545353697,
    117233398616, 115938198133, 114659256426, 113396100069, 112148276674, 110915353658,
    109696917078, 108492570568, 107301934340, 106124644261, 104960350994, 103808719195,
    102669426762, 101542164145, 100426633684, 99322549008, 98229634455, 97147624545,
    96076263471, 95015304633, 93964510191, 92923650653, 91892504481, 90870857721,
    89858503661, 88855242496, 87860881025, 86875232357, 85898115632, 84929355767,
    83968783204, 83016233678, 82071547994, 81134571821, 80205155491, 79283153809,
    78368425875, 77460834914, 76560248115, 75666536475, 74779574651, 73899240828,
    73025416577, 72157986733, 71296839277, 70441865215, 69592958472, 68750015786,
    67912936609, 67081623008, 66255979579, 65435913353, 64621333720, 63812152341,
    63008283077, 62209641911, 61416146883, 60627718019, 59844277265, 59065748428,
    58292057117, 57523130681, 56758898159, 55999290226, 55244239140, 54493678696,
    53747544178, 53005772315, 52268301236, 51535070429, 50806020701, 50081094139,
    49360234075, 48643385045, 47930492760, 47221504068, 46516366926, 45815030366,
    45117444466, 44423560320, 43733330013, 43046706591, 42363644037, 41684097245,
    41008021996, 40335374932, 39666113539, 39000196119, 38337581773, 37678230378,
    37022102568, 36369159716, 35719363912, 35072677948, 34429065300, 33788490110,
    33150917171, 32516311910, 31884640372, 31255869207, 30629965654, 30006897529,
    29386633208, 28769141615, 28154392212, 27542354983, 26933000424, 26326299529,
    25722223781, 25120745140, 24521836032, 23925469339, 23331618388, 22740256943,
    22151359193, 21564899744, 20980853608, 20399196200, 19819903321, 19242951156,
    18668316264, 18095975568, 17525906351, 16958086246, 16392493228, 15829105611,
    15267902037, 14708861468, 14151963185, 13597186778, 13044512140, 12493919461,
    11945389222, 11398902190, 10854439411, 10311982206, 9771512166, 9233011144,
    8696461252, 8161844856, 7629144570, 7098343255, 6569424006, 6042370158,
    5517165274, 4993793144, 4472237779, 3952483408, 3434514476, 2918315635,
    2403871743, 1891167864, 1380189258, 870921379, 363349875, -142539419,
    -646760483, -1149327115, -1650252935, -2149551388, -2647235745, -3143319111,
    -3637814421, -4130734448, -4622091807, -5111898950, -5600168178, -6086911637,
    -6572141323, -7055869087, -7538106631, -8018865517, -8498157165, -8975992859,
    -9452383745, -9927340837, -10400875016, -10872997036, -11343717521, -11813046973,
    -12280995768, -12747574161, -13212792291, -13676660175, -14139187717, -14600384707,
    -15060260822, -15518825631, -15976088592, -16432059058, -16886746273, -17340159383,
    -17792307428, -18243199347, -18692843984, -19141250081, -19588426286, -20034381152,
    -20479123140, -20922660617, -21365001860, -21806155059, -22246128312, -22684929635,
    -23122566955, -23559048116, -23994380881, -24428572928, -24861631856, -25293565186,
    -25724380358, -26154084737, -26582685610, -27010190191, -27436605619, -27861938959,
    -28286197206, -28709387283, -29131516043, -29552590270, -29972616680, -30391601922,
    -30809552578, -31226475167, -31642376140, -32057261887, -32471138734, -32884012946,
    -33295890727, -33706778218, -34116681505, -34525606612, -34933559506, -35340546097,
    -35746572237, -36151643726, -36555766305, -36958945662, -37361187433, -37762497200,
    -38162880491, -38562342786, -38960889511, -39358526042, -39755257708, -40151089786,
    -40546027507, -40940076051, -41333240555, -41725526106, -42116937745, -42507480471,
    -42897159234, -43285978941, -43673944457, -44061060600, -44447332150, -44832763839,
    -45217360363, -45601126372, -45984066478, -46366185253, -46747487226, -47127976890,
    -47507658698, -47886537065, -48264616366, -48641900941, -49018395092, -49394103084,
    -49769029146, -50143177471, -50516552217, -50889157507, -51260997429, -51632076037,
    -52002397351, -52371965358, -52740784011, -53108857232, -53476188909, -53842782899,
    -54208643028, -54573773088, -54938176843, -55301858025, -55664820337, -56027067451,
    -56388603010, -56749430626, -57109553885, -57468976343, -57827701527, -58185732937,
    -58543074046, -58899728296, -59255699108, -59610989870, -59965603947, -60319544677,
    -60672815372, -61025419319, -61377359778, -61728639985, -62079263150, -62429232461,
    -62778551079, -63127222141, -63475248762, -63822634032, -64169381018, -64515492763,
    -64860972288, -65205822592, -65550046650, -65893647416, -66236627821, -66578990776,
    -66920739168, -67261875865, -67602403711, -67942325533, -68281644135, -68620362299,
    -68958482791, -69296008353, -69632941708, -69969285561, -70305042597, -70640215479,
    -70974806854, -71308819349, -71642255573, -71975118115, -72307409546, -72639132420,
    -72970289272, -73300882619, -73630914961, -73960388779, -74289306539, -74617670688,
    -74945483657, -75272747859, -75599465691, -75925639534, -76251271752, -76576364692,
    -76900920687, -77224942052, -77548431088, -77871390078, -78193821291, -78515726982,
    -78837109388, -79157970733, -79478313224, -79798139057, -80117450409, -80436249444,
    -80754538314, -81072319153, -81389594083, -81706365212, -82022634634, -82338404427,
    -82653676659, -82968453383, -83282736637, -83596528448, -83909830829, -84222645779,
    -84534975286, -84846821324, -85158185854, -85469070826, -85779478175, -86089409826,
    -86398867690, -86707853667, -87016369645, -87324417499, -87631999093, -87939116279,
    -88245770898, -88551964778, -88857699736, -89162977580, -89467800103, -89772169089,
]
weights=(41,216,27,272,27,216,41)
def quadrature():
    # Rule on seven equidistant nodes is exact through degree seven.
    for j in range(8):
        assert sum(w*F(k,6)**j for k,w in enumerate(weights))==F(840,j+1)

    assert len(points)==450 and 4*(1-r)/s==F(32,116) and r/s==F(837,116)
    assert rate(F('-.09'))<xi**450
    assert F(cdf((32*S-837*S*9//100)//116),S)>xi**451
    # We use x coordinates in trillionths. Subdivide any longer piece.
    nodes={}
    def panel(a,b,kind):
        assert a<b
        h=(5997 if kind==0 else 32997)*10**6
        while a<b:
            d=min(h,b-a)
            for k,w in enumerate(weights):
                x=(a*6+k*d)*(S//10**12)//6
                assert x*6*10**12==(a*6+k*d)*S
                assert x%3200==0 and x*x%(2*S)==0
                key=(kind,x)
                nodes[key]=nodes.get(key,0)+w*d
            a+=d
    # 10^60 is not divisible by three. Arrange divisibility at all nodes.

    panel(-8*10**12-1,-9*10**10,-1)
    panel(10**12,8*10**12+2,1)
    a=-9*10**10
    for j in range(450,0,-1):
        y=points[j-1]
        l=y-6-(y-6-a)%3
        h=l+15+((10**12-l)%3 if j==1 else 0)
        assert rate(F(l,10**12))<xi**j
        assert F(cdf(((32*10**12+837*h)*S//(116*10**12))),S)>xi**j
        panel(a,l,0)
        a=h
    panel(a,10**12,0)
    return nodes

def verify_errors():
    assert 7<r/s<F('8.1') and F('4.93')*F('.28')<F('1.5')
    assert F('8.1')*F('.4')*upper(F('.486')**2/2)<F('3.7')
    assert 1+2/(1-xi**3)*F('.06')*F('3.7')<66
    assert F('8.57')*upper(F('4.93')*F('.15'))<19
    assert 66*upper(F('.512')+19*F('.046'))<270
    assert upper(F('.56'))<2
    assert 2*upper(-32+F('8.08'))/F('6.99')<F('2e-11')
    assert rate(F('-.99'))<F('4e-12')
    assert (4*(1-r)+r)/s>F('7.49')
    assert tailupper(-F('7.49'))<F('7e-14')
    # Bound the exponential moment of the weighted count at 1/8.
    for i in range(-99,-9):
        B=sum(F(raw,S)*upper(-F(L,T)*F(i,100))*(upper(F(d,8))-1)
              for (L,raw,m),(_,_,d) in zip(lists,M))
        n=int(8*(B+30))
        assert F(n+1,8)>B+30 and rate(F(i+1,100))<xi**n,i
    assert upper(-30)<F('1e-13')
    quad=2*(270*F('1.09')*F('.05')**8+2*F('14.93')*F('.06')**8)/F('.94')
    proxy=4*(F('4e-12')/4+F('7e-14')*upper(F('3.5'))/46)/F('.000044')
    holes=2*450*17*F('1e-12')
    assert quad+proxy+holes+F('2e-11')<F('2e-7')

xi_lo,xi_hi=[S],[S]
for _ in range(451):
    xi_lo.append(434*xi_lo[-1]//435)
    xi_hi.append(up(434*xi_hi[-1],435))

def weights_before(a,b,top,d):
    # Coefficients of exp(sum_{j<d} W_j z^j), bounded outwards.
    lo=[S]+[0]*top
    hi=[S]+[0]*top
    for k in range(1,top+1):
        l=h=0
        for j in range(3,min(k+1,d)):
            l+=j*a[j]*lo[k-j]
            h+=j*b[j]*hi[k-j]
        lo[k]=l//(k*S)
        hi[k]=up(h,k*S)
    return lo,hi


def shifted(a,b,top,d,q):
    # Prefix sums of c_k and c_k xi^k evaluate all shifts in linear time.
    lo,hi=weights_before(a,b,top,d)
    low=high=totlo=tothi=0
    out=[]
    for k in range(top+1):
        low+=lo[k]*xi_lo[k]
        high+=hi[k]*xi_hi[k]
        totlo+=lo[k]
        tothi+=hi[k]
        j=top-k
        if j%d==0:
            l=low*xi_lo[j]//S-q*tothi
            h=up(high*xi_hi[j],S)-q*totlo
            out.append((max(0,l//S),up(h,S)))
    return out[::-1]

def values(kind,x):
    if kind==0:
        q=cdf((32*S+837*x)//116)
        assert q>xi_hi[451]
        top=450
        while top and xi_hi[top]<=q:top-=1
        assert xi_lo[top]>=q
    u=v=0
    a=[0]*11
    b=[0]*11
    last=0
    for (lo,hi),(L,raw,m),(_,_,d) in zip(powers(x),lists,M):
        u+=m*lo//S
        v+=up(m*hi,S)
        e,f=expbox(-u)
        e=max(0,e-(v-u))
        if kind<0:
            yield S-f,S-e
            continue
        if kind>0:
            yield e-S,f-S
            continue
        if last!=d:
            sums=shifted(a,b,top,d,q)
            last=d
        a[d]+=raw*lo//S
        b[d]+=up(raw*hi,S)
        p,t=expbox(-sum(a))
        p=max(0,p-(sum(b)-sum(a)))
        low,high=sums[-1]
        for j in range(len(sums)-1,0,-1):
            l,h=sums[j-1]
            low=l+a[d]*low//(S*j)
            high=h+up(b[d]*high,S*j)
        # The expression decreases with Q, with slope in [-2,0].
        yield (S-2*q+e-2*up(t*high,S)-2*S//10**14-2,
               S-2*q+f-2*(p*low//S))

def check_integrals():
    vals=[0]*len(lists)
    nodes=quadrature()
    for (kind,x),wt in nodes.items():
        g,h=expbox(4*x-x*x//(2*S))
        last=0
        for k,(lo,hi) in enumerate(values(kind,x)):
            assert lo<=hi
            delta=lo-last
            vals[k]+=wt*min(g*delta,h*delta)
            last=hi
    scaled=[v*10**8//(840*10**12*S*m) for v,(_,_,m) in zip(vals,lists)]
    print('Quadrature nodes',len(nodes))
    print('Lowest baseline quadrature sum in units of 10^-8',min(scaled))


    return scaled

a=F(82,1000)
bb=F(110,1000)
n1=69
n0=32
def check_early():
    assert all(381*T//100<=L<=392*T//100 and d==3 for L,m,d in M[:n0])
    assert sum(w for L,w,m in lists[:n0])<355*S//1000
    assert upper(F('.26')**2/2)<F('1.035')
    assert s*s-a*a<F('.111')**2
    assert tailupper(F(-3,2))<F('.07')
    assert F('.93')*F('.99')>F('.92')
    events=[(3,6,-65),(7,60,-175),(61,300,-310),(301,1200,-500),(1201,None,-950)]
    worst=100
    for j,k,t0 in events:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+F('.111')*F(3,2))/a)
        assert q<(xi**(3*k) if k else xi**15400/100)
        z=F('.355')*upper(max(-F('3.81')*t,-F('3.92')*t))
        A=F('3.81')*j-4
        slope=A+t-F('3.92')*z
        assert slope>0
        def term(l):
            u,v=F(l,500),F(l+1,500)
            y=(A+t)*u-v*v/2-z*(upper(F('3.92')*v)-1)
            return lower(min(y,2))
        ratio=slope*sum(term(l) for l in range(400))/500
        assert ratio>F('1.3')
        worst=min(worst,ratio)
    print("First-block multiple-hit ratio in hundredths",int(worst*100))

def check_eta():
    xs=list(map(F,['-2.46343148349', '-2.35893460473', '-2.27538150032', '-2.20536986934', '-2.14487555092', '-2.09145806309', '-2.04352146315', '-1.99996270492']))
    for d in range(3,11):assert tailupper(xs[d-3])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    ra=F(isqrt(int(S*S*(1-a*a))),S)
    rb=F(isqrt(int(S*S*(1-bb*bb))),S)
    assert ra>0 and ra**2<=1-a*a and rb>0 and rb**2<=1-bb*bb
    ls=[(F(L,T),F(raw,S),xs[d-3]) for (L,raw,m),(_,_,d) in zip(lists,M)]
    linear=0
    for i,(l,raw,x) in enumerate(ls):
        y=(x-a*(4+r*l))/ra if i<n0 else ((x-bb*(4+r*l))/rb if i<n1 else (x-s*(4+r*l))/r)
        assert y<0
        linear+=raw*lower(expo(l))*F(cdf(y*S//1),S)
    quad=sum(raw*n*upper(expo(l+k)) for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-25',int((linear-quad)*10**25))
    assert linear-quad>F('6.07154e-17')

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('6.07154e-17')
    q=p-(p-Box(1)/2**74)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('6.00505e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    low=Box('0.23826376374314652441800125184414661')
    print("Gap to the lower estimate",(q-low).fmt(43))
    assert q-low<Box('3.591639e-17')
    assert q<Box('.238263763743146560334386')
    assert previous-q>Box('5.1087e-21')


G=8000
K=7
J0,J1=-3*G//10,7*G//10
H=11*G//20
R=10**13
assert G%20==0 and S%(G*T)==0 and S%R==0 and R<=10**13
def convolver(var,H=H):
    # Each cell has length 1/G and noise has variance var/r^2.
    sg=F(isqrt(int(S*S*var)),S)
    assert sg>0 and sg*sg<=var<=(sg+F(1,S))**2
    def boundary(j):
        x,y=F(j,G)*r/sg,F(j,G)*r/(sg+F(1,S))
        lo=min(x,y)*S//1
        assert max(x,y)*S-lo<1000
        return cdf(lo)
    c=[boundary(j) for j in range(-H,H+1)]
    masses=[max(0,(v-u-S//10**14-1001)//(S//R)) for u,v in zip(c,c[1:])]
    extra=R-sum(masses)
    assert 0<=extra<R//10**8
    # Integer convolution with no carries, in base 2^96.
    assert R**2<2**96
    def pack(x):
        return int.from_bytes(b''.join(y.to_bytes(12,'little') for y in x),'little')
    w=pack(reversed(masses))
    def conv(x,upper):
        assert min(x)>=0 and max(x)<=R
        a=pack(x)*w
        data=a.to_bytes((len(x)+2*H)*12,'little')
        bias=(R*extra+R-1) if upper else 0
        return [min(R,(int.from_bytes(data[12*j:12*j+12],'little')+bias)//R)
                for j in range(2*H-1,len(x))]
    return conv

def prices():
    # Enclose E(h - min(Q_1,h)) and E(Q_b - min(Q_1,h)).
    g=convolver(bb*bb-a*a)
    f=convolver(s*s-bb*bb)
    def grid(n,sd):
        return [cdf((4*(1-r)+r*F(j,G))*S//sd)//(S//R)
                for j in range(J0-n,J1+n+1)]
    qa=grid(2*H,a)
    qb=grid(H,bb)
    # Initial arrays are lower bounds in units of 1/R with error <= 2/R.
    # The inner convolution yields bounds on the grid nodes.
    data={}
    for k in range(K+2):
        t=xi**(3*k)*R//1
        if k==0:
            dl=[max(0,R-q-2) for q in qb]
            dh=[R-q for q in qb]
            rl=rh=[0]*len(qb)
        else:
            dl=g([max(0,t-q-2) for q in qa[1:]],False)
            dh=g([min(R,max(0,t+1-q)) for q in qa[:-1]],True)
            rl=g([max(0,q-t-1) for q in qa[:-1]],False)
            rh=g([min(R,max(0,q+2-t)) for q in qa[1:]],True)
        assert len(dl)==len(dh)==len(rl)==len(rh)==len(qb)
        for l in range(K+2-k):
            h=xi**(3*k+4*l)*R//1
            gap=t-h
            # D=(D_inner-gap)_+, Remainder=max(R_inner,Q_b-h).
            # Outer maxima/minima span the noise panel and one x panel.
            d0=f([max(0,q-gap-1) for q in dl[2:]],False)
            d1=f([min(R,max(0,q-gap+1)) for q in dh[:-2]],True)
            r0=f([max(q,y-h-1) for q,y in zip(rl[:-2],qb[:-2])],False)
            r1=f([min(R,max(q,y+2-h)) for q,y in zip(rh[2:],qb[2:])],True)
            assert len(d0)==len(d1)==len(r0)==len(r1)==J1-J0
            data[k,l]=list(zip(d0,r0,d1,r1))
    return data


def integrated_low(v,mv,other):
    # v and mv are lower bounds on intensity parameters. 'other'
    # bounds their possible joint sum from above.
    assert 0<mv<=other-v
    a=expbox(-v)[0]
    b=expbox(-v-mv)[1]
    h=expbox(v+mv-other)[0]
    net=0
    yield max(0,(a-b)*h//mv)
    for l in range(1,K+1):
        net+=a-b
        a=a*v//(l*S)
        b=up(b*(v+mv),l*S)
        yield max(0,(net+a-b)*h//mv)

def integrated_high(v,mv,other):
    assert 0<mv and v+mv>=other
    a=expbox(-v)[1]
    b=expbox(-v-mv)[0]
    h=expbox(v+mv-other)[1]
    net=0
    for l in range(K+1):
        if l:
            a=up(a*v,l*S)
            b=b*(v+mv)//(l*S)
        net+=a-b
        yield up(net*h,mv)

def middle(data):
    sums=[0]*n1
    prev=list(powers(J0*(S//G),n1))
    for j in range(J0,J1):
        x,y=j*(S//G),(j+1)*(S//G)
        nxt=list(powers(y,n1))
        lo=sum(lists[i][1]*nxt[i][0]//S for i in range(n0))
        hi=sum(up(lists[i][1]*prev[i][1],S) for i in range(n0))
        # Factors including e^{-E} are shared by the whole middle block.
        low,high=expbox(-hi)[0],expbox(-lo)[1]
        A0=[low]
        A1=[high]
        for k in range(1,K+1):
            A0.append(A0[-1]*lo//(k*S))
            A1.append(up(A1[-1]*hi,k*S))
        col=[]
        for l in range(K+1):
            tot=0
            for k in range(K+1-l):
                u=min(data[k,l+1][j-J0][2:])
                v=min(data[k,l][j-J0][:2])
                tot+=(u-v)*(A1[k] if u>=v else A0[k])
            col.append(up(tot,R))
        vl=vh=0
        for i in range(n0,n1):
            L,w,m=lists[i]
            ml=w*nxt[i][0]//S
            mh=up(w*prev[i][1],S)
            low=integrated_low(vl,ml,vh+mh)
            high=integrated_high(vh,mh,vl+ml)
            t=sum(c*(v if c>=0 else u) for c,u,v in zip(col,low,high))
            sq=0 if x<=0<=y else min(x*x,y*y)//(2*S)
            e=expbox(up((4*T-L)*y,T)-sq)[1]
            f=expbox(((4*T-L)*x)//T-up(max(x*x,y*y),2*S))[0]
            sums[i]+=up(t*(e if t>=0 else f),S*S)
            vl+=ml
            vh+=mh
        prev=nxt
    assert min(sums[n0:n1])>0
    loss=[up(v*2*10**8,(S-xi_hi[4])*G) for v in sums]
    print("Largest middle loss on the mesh in units of 10^-8",max(loss))
    return loss

def late(data):
    totals=[0]*len(M)
    assert all(5<=d<=10 for _,_,d in M[n1:])
    for j in range(G//10,11*G//20):
        x,y=j*(S//G),(j+1)*(S//G)
        q=cdf((32*S+837*x)//116)
        probs=list(zip(powers(x),powers(y)))
        W=E=B=0
        for i,(((lo,hi),(l,h)),(L,raw,m)) in enumerate(zip(probs,lists)):
            W+=up(raw*hi,S)
            if i<n0:E+=raw*l//S
            else:B+=raw*l//S
            if i==n1-1:break
        cut=[[0]*26 for _ in range(11)]
        pk=S
        for k in range(5):
            if k:pk=pk*E//(S*k)
            pkl=pk
            for l in range(5-k):
                if l:pkl=pkl*B//(S*l)
                if not k+l:continue
                w=3*k+4*l
                hp=xi_hi[w]
                lo,hi=data[k,l][j-J0][:2]
                lo*=S//R
                hi*=S//R
                for t in [0]+list(range(5,26)):
                    yl,yh=xi_lo[w+t],xi_hi[w+t]
                    left=lo-max(0,hp-yl) if t else lo
                    for d in range(5,11):
                        room=yl*(S-xi_hi[d])//S-max(yh-q,0)
                        cut[d][t]+=pkl*max(0,min(left,hi,room))//S
        prior=[0]*26
        for i in range(n1,len(M)):
            L,raw,m=lists[i]
            d=M[i][2]
            W+=up(raw*probs[i][0][1],S)
            t=min((4*T-L)*x,(4*T-L)*y)//T-up(y*y,2*S)-W
            val=cut[d][0]+sum(cut[d][k]*prior[k] for k in range(5,26))//S
            totals[i]+=2*expbox(t)[0]*val//(S-xi_lo[d])
            w=raw*probs[i][1][0]//S
            for t in range(25,d-1,-1):
                v=w
                for k in range(1,t//d+1):
                    prior[t]+=(v if t==k*d else v*prior[t-k*d]//S)
                    v=v*w//(S*(k+1))
    out=[v*10**8//(G*S) for v in totals]
    print("Minimum recovered late increment in units of 10^-8",min(out[n1:]))
    return out


def tail(d):
    assert d in (3,4)
    assert K==7 and J0*10==-3*G and J1*10==7*G
    bounds=[(8,F('1.45')),(10,F('1.34')),(12,F('1.24')),(16,F('1.06')),
            (20,F('.95')),(24,F('.82')),(32,F('.63')),(40,F('.46')),(60,F('.17'))]
    assert all(tailupper(z)<xi**(d*t) for t,z in bounds)
    assert F('.110')**2<s*s-a*a<F('.111')**2
    assert max(tailupper((4*(1-r)-r)/s),tailupper(-(4*(1-r)+r)/s))<F('3e-12')
    large=F(1,10**11)
    for j in range(-1000,1000):
        x,y=F(j,1000),F(j+1,1000)
        V=F('.355' if d==3 else '.904')*upper(max(-F('3.78')*x,-F('3.95')*x))
        u=min(rate(y),tailupper(-(4*(1-r)+r*x)/s))
        w=V*S//1
        p=expbox(-up(V.numerator*S,V.denominator))[0]
        rest=[S]
        for k in range(1,61):
            rest.append(rest[-1]-p)
            p=p*w//(k*S)
        assert rest[-1]>=0
        start=0
        for t,z in bounds:
            if start or j<-300 or j>=700:
                val=4*(1-r)+r*y-a*z
                v=min(u,(1-xi**(d*t))*tailupper(val/(F('.110') if val>=0 else F('.111'))))
                large+=rest[start]*v/(1000*S)
            start=t
        large+=rest[start]*u/(1000*S)
    term=2*F('1.035')*large/(1-xi**d)
    print('Omitted cost in units of 10^-8 for weight',d,'is at most',int(term*10**8)+1)
    return int(term*10**8)+1

def check_small(early):
    assert all(378*T//100<=L<=395*T//100 for L,w,m in lists[:n1])
    assert all(d==4 for _,_,d in M[n0:n1])
    assert sum(w for L,w,m in lists[:n1])<904*S//1000
    assert F('.082')**2 < s*s-bb*bb < F('.083')**2
    assert tailupper(F('2.08'))<xi**8
    assert F('.110')**2<s*s-a*a<F('.111')**2
    # Lower bound at size two in either of the first groups.
    def sign(x):
        t=(a if early else bb)*F('2.08')-4*(1-r)-r*x
        return 2*cdf(t*S//((F('.111') if early else F('.083')) if t>=0 else (F('.110') if early else F('.082'))))-S
    assert sign(F('-.8'))>0
    assert F(43,100)*F('3.78')>F(2,5)*F('3.95')
    assert F('.95')*F('3.78')>F('.904')*F('3.95')
    G=1000
    sm=0
    for j in range(-800,2000):
        x,y=F(j,G),F(j+1,G)
        B,L=(F('.904'),F('3.95')) if j<0 else (F('.95'),F('3.78'))
        if early:B=F(2,5) if j<0 else F(43,100)
        h=sign(y)
        if h>0:
            term=lower(-F('3.56')*y-max(x*x,y*y)/2+B*(1-upper(-L*x)))
        else:
            term=upper(-F('3.56')*x-min(x*x,y*y)/2+B*(1-lower(-L*y)))
        sm+=h*term
    tail=upper(-F('3.56')*2-2+F('.95'))/F('3.56')
    print("Size-two balance lower in millionths", "early" if early else "middle",int((sm/(G*S)-tail)*10**6))
    assert sm/(G*S)-tail>F('.16')
    if early:return
    events=[(3,4,30),(5,15,-40),(16,60,-145),(61,300,-340),(301,1200,-630),(1201,None,-1150)]
    worst=100
    for j,k,t0 in events:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+F('.083')*F(3,2))/bb)
        assert q<(xi**(4*k) if k else xi**15400/100)
        z=F('.904')*upper(max(-F('3.78')*t,-F('3.95')*t))
        A=F('3.78')*j-4
        slope=A+t-F('3.95')*z
        assert slope>0
        def term(l):
            u,v=F(l,500),F(l+1,500)
            y=(A+t)*u-v*v/2-z*(upper(F('3.95')*v)-1)
            return lower(min(y,2))
        ratio=slope*sum(term(l) for l in range(400))/500
        assert ratio>F('1.5')
        worst=min(worst,ratio)
    print("Middle multiple-hit ratio in hundredths",int(worst*100))


def single_grid():
    H=7*G//10
    f=convolver(s*s-a*a,H)
    q=[cdf((4*(1-r)+r*F(j,G))*S//a)//(S//R)
       for j in range(J0-H,J1+H+1)]
    data={0:[(0,0,0,0)]*(J1-J0)}
    for k in range(1,K+2):
        h=xi**(3*k)*R//1
        d0=f([max(0,h-z-2) for z in q[2:]],False)
        d1=f([min(R,max(0,h+1-z)) for z in q[:-2]],True)
        r0=f([max(0,z-h-1) for z in q[:-2]],False)
        r1=f([min(R,max(0,z+2-h)) for z in q[2:]],True)
        assert len(d0)==len(d1)==len(r0)==len(r1)==J1-J0
        data[k]=list(zip(d0,r0,d1,r1))
    return data

def early(data):
    sums=[0]*n0
    prev=list(powers(J0*(S//G),n0))
    for j in range(J0,J1):
        x,y=j*(S//G),(j+1)*(S//G)
        nxt=list(powers(y,n0))
        col=[]
        for k in range(K+1):
            u=min(data[k+1][j-J0][2:])
            v=min(data[k][j-J0][:2])
            col.append((u-v)*(S//R))
        vl=vh=0
        for i in range(n0):
            L,w,m=lists[i]
            ml=w*nxt[i][0]//S
            mh=up(w*prev[i][1],S)
            low=integrated_low(vl,ml,vh+mh)
            high=integrated_high(vh,mh,vl+ml)
            t=sum(c*(v if c>=0 else u) for c,u,v in zip(col,low,high))
            sq=0 if x<=0<=y else min(x*x,y*y)//(2*S)
            e=expbox(up((4*T-L)*y,T)-sq)[1]
            f=expbox(((4*T-L)*x)//T-up(max(x*x,y*y),2*S))[0]
            sums[i]+=up(t*(e if t>=0 else f),S*S)
            vl+=ml
            vh+=mh
        prev=nxt
    assert min(sums)>0
    loss=[up(v*2*10**8,(S-xi_hi[3])*G) for v in sums]
    print("Largest early loss on the mesh in units of 10^-8",max(loss))
    return loss


if __name__=='__main__':
    check_cost()
    check_eta()
    check_early()
    check_small(True)
    check_small(False)
    check_large()
    verify_errors()
    check_balances()
    base=check_integrals()
    A=early(single_grid())
    data=prices()
    B=middle(data)
    C=late(data)
    a0=min(base[i]-A[i] for i in range(n0))-tail(3)
    b0=min(base[i]-B[i] for i in range(n0,n1))-tail(4)
    c0=min(base[i]+C[i] for i in range(n1,len(M)))
    print("Least net sums in units of 10^-8, by group",a0,b0,c0)
    assert min(a0,b0,c0)>400
