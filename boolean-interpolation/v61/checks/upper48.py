"""Four nested selector segments. Run with assertions enabled."""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
T = 10**7
M = [
    (38414503, 26822812120228470, 3),
    (38483163, 28115239278830329, 3),
    (38535610, 29401947160632563, 3),
    (38581598, 30682548170360284, 3),
    (38623830, 31956687661332295, 3),
    (38663565, 33224038543873035, 3),
    (38701515, 34484300087181894, 3),
    (38738125, 35737196122137198, 3),
    (38773695, 36982473843165527, 3),
    (38808438, 38219905006372394, 3),
    (38842511, 39449280537954190, 3),
    (38876033, 40670414128590219, 3),
    (38909096, 41883138639050660, 3),
    (38941773, 43087306699261908, 3),
    (38289869, 44282789510175893, 3),
    (38316195, 45469477442835422, 3),
    (38342464, 46647278241178157, 3),
    (38368686, 47816117022036614, 3),
    (38394871, 48975936275138168, 3),
    (38421028, 50126693466843689, 3),
    (38447162, 51268363436408903, 3),
    (38473281, 52400936598788372, 3),
    (38499390, 53524416548374136, 3),
    (38525493, 54638823054322408, 3),
    (38551594, 55744189664292223, 3),
    (38577697, 56840563105380087, 3),
    (38603805, 57928003284119989, 3),
    (38629920, 59006583286483389, 3),
    (38656046, 60076388778813888, 3),
    (38682183, 61137515611565863, 3),
    (38708334, 62190073413696507, 3),
    (38734501, 63234180201077774, 3),
    (38175232, 48257900775872198, 4),
    (38197217, 49029490680580213, 4),
    (38219253, 49795050356849016, 4),
    (38241338, 50554698556006965, 4),
    (38263471, 51308561676248257, 4),
    (38285651, 52056771963370381, 4),
    (38307877, 52799467960589754, 4),
    (38330149, 53536793159094805, 4),
    (38352466, 54268898247124171, 4),
    (38374827, 54995937961257225, 4),
    (38397232, 55718071986045356, 4),
    (38419680, 56435465853643244, 4),
    (38442170, 57148289144546306, 4),
    (38464703, 57856715037775063, 4),
    (38487278, 58560921660322051, 4),
    (38509894, 59261091637336182, 4),
    (38532552, 59957409843044557, 4),
    (38555252, 60650066099646292, 4),
    (38577993, 61339252478418691, 4),
    (38600776, 62025165098979798, 4),
    (38623599, 62708003229657121, 4),
    (38646465, 63387968837671994, 4),
    (38669372, 64065265689508302, 4),
    (38692321, 64740102499621946, 4),
    (38715312, 65412688432284462, 4),
    (38738345, 66083236700108128, 4),
    (38761421, 66751961865152133, 4),
    (38784541, 67419081188369496, 4),
    (38807704, 68084814179791419, 4),
    (38830910, 68749382598527298, 4),
    (38854162, 69413010452764714, 4),
    (38877459, 70075923999769438, 4),
    (38900801, 70738350846254154, 4),
    (38924190, 71400521297825373, 4),
    (38947626, 72062667459352154, 4),
    (38971109, 72725023684781749, 4),
    (38994642, 73387826577139596, 4),
    (38203922, 237236575571902232, 5),
    (38279716, 239365137404515716, 5),
    (38354597, 241497440240650664, 5),
    (38428674, 243634268019411724, 5),
    (38502039, 245776407562032604, 5),
    (38574775, 247924661541456860, 5),
    (38646954, 250079831189563508, 5),
    (38718641, 252242732148876872, 5),
    (38789892, 254414184385114868, 5),
    (38860760, 256595013628253532, 5),
    (38931290, 258786060018914216, 5),
    (39001526, 260988169461976384, 5),
    (39071506, 263202193626577624, 5),
    (39141265, 265429000033565364, 5),
    (39210836, 267669459085916088, 5),
    (39280249, 269924458479380660, 5),
    (39349533, 272194890232903520, 5),
    (39418713, 274481660776074420, 5),
    (39487815, 276785688066999360, 5),
    (39556860, 279107901592300588, 5),
    (39625872, 281449243808181112, 5),
    (39694871, 283810668699360200, 5),
    (39763875, 286193147543331484, 5),
    (39832905, 288597661705040304, 5),
    (39901977, 291025212724335440, 5),
    (39971110, 293476813669581904, 5),
    (40040319, 295953496342983612, 5),
    (40109621, 298456306957389792, 5),
    (40179031, 300986316223746676, 5),
    (40248564, 303544604940452232, 5),
    (40318235, 306132281286130488, 5),
    (40388059, 308750469291115328, 5),
    (40458049, 311400316042773112, 5),
    (40528219, 314082990244438160, 5),
    (40674911, 66075767322480373, 6),
    (40692369, 66649746073863732, 6),
    (40709953, 67231333671919013, 6),
    (40727664, 67820794915931934, 6),
    (40745505, 68418400616522737, 6),
    (40763477, 69024427595646186, 6),
    (40781582, 69639158686591566, 6),
    (40799821, 70262883034549413, 6),
    (40818197, 70895897599445140, 6),
    (40836712, 71538505653105411, 6),
    (40855367, 72191018582658493, 6),
    (40874166, 72853755289400808, 6),
    (40893109, 73527042489363658, 6),
    (40912200, 74211216216146851, 6),
    (40931441, 74906620618651806, 6),
    (40950835, 75613609463915174, 6),
    (40970383, 76332546137108843, 6),
    (40990089, 77063803942106664, 6),
    (41009955, 77807767003184629, 6),
    (41029984, 78564829964454142, 6),
    (41050180, 79335399492695655, 6),
    (41070544, 80119893375658486, 6),
    (41091080, 80918742626027900, 6),
    (41111791, 81732391180858389, 6),
    (41132681, 82561295901573668, 6),
    (41153753, 83405928377367029, 6),
    (41175010, 84266774925201348, 6),
    (41196455, 85144337491509258, 6),
    (41218094, 86039133351626425, 6),
    (41239929, 86951697814892082, 6),
    (41261964, 87882582721815400, 6),
    (41284204, 88832359149176021, 6),
    (41306652, 89801616808890608, 6),
    (41329313, 90790965550846473, 6),
    (41440526, 78776977614701324, 7),
    (41463388, 79662089963866693, 7),
    (41486474, 80566125461200423, 7),
    (41509787, 81489684554982204, 7),
    (41533334, 82433389617075818, 7),
    (41557118, 83397885974627221, 7),
    (41581147, 84383841910064537, 7),
    (41605424, 85391950982418731, 7),
    (41629956, 86422932801097161, 7),
    (41654748, 87477534057581657, 7),
    (41679807, 88556529815051113, 7),
    (41705138, 89660725313853120, 7),
    (41730748, 90790957519051074, 7),
    (41756644, 91948095636273221, 7),
    (41782833, 93133043690957838, 7),
    (41809321, 94346742333824867, 7),
    (41836116, 95590170130498509, 7),
    (41863225, 96864345624903374, 7),
    (41890657, 98170329660585150, 7),
    (41918419, 99509227444106752, 7),
    (41946519, 100882190608444475, 7),
    (41974967, 102290419534308658, 7),
    (42003771, 103735166961086951, 7),
    (42032941, 105217739534391428, 7),
    (42062485, 106739500901152807, 7),
    (42092415, 108301875320563720, 7),
    (42122739, 109906351275021968, 7),
    (42153470, 111554483533526679, 7),
    (42184618, 113247898052244157, 7),
    (42216193, 114988295843375670, 7),
    (42248210, 116777456844025227, 7),
    (42280678, 118617244300916398, 7),
    (42313612, 120509610444731730, 7),
    (42424983, 107272543310619497, 8),
    (42458637, 109027844565307034, 8),
    (42492793, 110834845433356346, 8),
    (42527466, 112695613519717559, 8),
    (42562671, 114612319459376565, 8),
    (42598423, 116587243469703783, 8),
    (42634740, 118622782128745984, 8),
    (42671640, 120721454927575060, 8),
    (42709139, 122885913308010460, 8),
    (42747257, 125118946989024889, 8),
    (42786014, 127423495263897358, 8),
    (42825429, 129802654682277251, 8),
    (42865524, 132259689895451247, 8),
    (42906322, 134798045631325550, 8),
    (42947846, 137421357313749747, 8),
    (42990119, 140133465296929643, 8),
    (43033168, 142938427744181737, 8),
    (43077018, 145840536443947476, 8),
    (43121698, 148844332625807522, 8),
    (43167237, 151954625035926620, 8),
    (43213664, 155176508464384594, 8),
    (43261013, 158515385209767124, 8),
    (43309316, 161976986995642658, 8),
    (43358609, 165567399372412985, 8),
    (43408929, 169293088830480540, 8),
    (43530820, 154097475540898078, 9),
    (43583023, 157672517467685175, 9),
    (43636366, 161387508284633037, 9),
    (43690894, 165249838274357747, 9),
    (43746655, 169267390941166512, 9),
    (43803699, 173448582621605215, 9),
    (43862077, 177802406116381361, 9),
    (43921846, 182338478544731169, 9),
    (43983065, 187067094627643441, 9),
    (44045795, 191999283791390047, 9),
    (44110102, 197146874710600876, 9),
    (44176055, 202522564676989245, 9),
    (44243730, 208139998418309473, 9),
    (44313203, 214013853552583837, 9),
    (44384558, 220159934487217842, 9),
    (44457885, 226595279789723034, 9),
    (44533276, 233338277199053045, 9),
    (44610833, 240408795526716263, 9),
    (44690663, 247828328018808353, 9),
    (44820185, 131612608857758527, 10),
    (44868428, 135829116710807152, 10),
    (44918196, 140264426895922647, 10),
    (44969569, 144933890784311564, 10),
    (45022633, 149854225558115590, 10),
    (45077478, 155043662044718790, 10),
    (45134204, 160522111910309361, 10),
    (45192915, 166311356490255261, 10),
    (45253725, 172435260672632750, 10),
    (45316757, 178920015872399417, 10),
    (45382144, 185794416961906686, 10),
    (45450028, 193090177919921362, 10),
    (45520565, 200842292721258002, 10),
    (45593923, 209089449956106988, 10),
    (45670285, 217874508736414333, 10),
    (45749851, 227245048622940538, 10),
    (45832838, 237254004236117291, 10),
    (45919484, 247960402874702266, 10),
    (46010049, 259430221913350934, 10),
    (46104820, 271737390514631148, 10),
    (46204112, 284964962572091061, 10),
    (46308271, 299206496600652102, 10),
    (46417683, 314567683570395385, 10),
    (46532774, 331168276206386409, 10),
    (46654017, 349144384043827114, 10),
    (46781942, 368651216230672086, 10),
    (46917140, 389866372807947661, 10),
    (47060276, 412993815530962274, 10),
    (47207793, 414101700944108787, 10),
    (47355582, 414101700944108787, 10),
    (47503464, 414101700944108787, 10),
    (47651456, 414101700944108787, 10),
    (47799574, 414101700944108787, 10),
    (47947836, 414101700944108787, 10),
    (48077510, 309425095340948818, 10),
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
        (16460,-1196),(None,-1196)]
def check_large():
    assert cap(F('-1.16'))<1250
    assert upper(F('.2'))<F('1.222') and F('.222')*1250-F('.2')*1540 < -30
    assert tailupper(F('-5.16'))+upper(-30)<F(13,10**8)
    assert xi**16001*13/10**8<F(1,2**76)
    assert xi**460<F(7,20)
    n=0
    assert groups[-1][0] is None
    gaps=[]
    for end,u in groups:
        assert end is None or n<end<=16460
        t=F(u,1000)
        val=xi**(end or 16460)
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
        # The complete factor exp(-A_j x - x^2/2) decreases on each
        # panel for j >= 2. Include all length factors before using it.
        for idx in range(n1,len(lists)):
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
    result=min(min(y[2:]) for y in out[n1:])//G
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

a,b,c=F('.072'),F('.093'),F('.113')
cuts=[0,14,32,69]
sizes=[a,b,c,s]
degree=[3,3,4]
n1=69
assert cuts[-1]==n1 and a<b<c<s

def check_eta():
    xs=list(map(F,['-2.46343148349', '-2.35893460473', '-2.27538150032', '-2.20536986934', '-2.14487555092', '-2.09145806309', '-2.04352146315', '-1.99996270492']))
    for d in range(3,11):assert tailupper(xs[d-3])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    roots=[F(isqrt(int(S*S*(1-u*u))),S) for u in sizes]
    assert all(z>0 and z*z<=1-u*u for z,u in zip(roots,sizes))
    ls=[(F(L,T),F(raw,S),xs[d-3]) for (L,raw,m),(_,_,d) in zip(lists,M)]
    linear=0
    for i,(l,raw,x) in enumerate(ls):
        j=sum(i>=cut for cut in cuts[1:])
        y=(x-sizes[j]*(4+r*l))/roots[j]
        assert y<0
        linear+=raw*lower(expo(l))*F(cdf(y*S//1),S)
    quad=sum(raw*n*upper(expo(l+k)) for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-25',int((linear-quad)*10**25))
    assert linear-quad>F('6.0936418e-17')

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('6.0936418e-17')
    q=p-(p-Box(1)/2**78)/(32*(1-eta))
    previous=p-(p-Box(1)/2**74)/(32*(1-Box('6.07154e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    low=Box('0.23826376374314652441800125184414661')
    print("Gap to the lower estimate",(q-low).fmt(43))
    assert q-low<Box('3.591469e-17')
    assert q<Box('.238263763743146560332686')
    assert previous-q>Box('1.70027e-21')


G=8000
K=7
J0,J1=-4*G//10,7*G//10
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


def prices():
    # Each prefix supplies four arrays evaluated at grid nodes. The two
    # distances to the clipped tail are nonincreasing and nondecreasing.
    # Only the final step encloses an x interval in addition to the noise.
    data={}
    grids=[]
    kernels=[]
    for j,u in enumerate(sizes[:-1]):
        grids.append([cdf((4*(1-r)+r*F(x,G))*S//u)//(S//R)
                      for x in range(J0-(3-j)*H,J1+(3-j)*H+1)])
        kernels.append(convolver(sizes[j+1]**2-u*u))
    def visit(prefix,bounds,weight):
        j=len(prefix)
        if j==3:
            assert all(len(v)==J1-J0 for v in bounds)
            data[prefix]=list(zip(*bounds))
            return
        dl,rl,dh,rh=bounds
        q=grids[j]
        assert len(q)==len(dl)==len(rl)==len(dh)==len(rh)
        g=kernels[j]
        step=2 if j==2 else 1
        top=xi**weight*R//1
        for m in range(K+2-sum(prefix)):
            w=weight+degree[j]*m
            h=xi**w*R//1
            gap=top-h
            d0=g([max(0,y-gap-1) for y in dl[step:]],False)
            d1=g([min(R,max(0,y-gap+1)) for y in dh[:-step]],True)
            r0=g([max(u,y-h-1) for u,y in zip(rl[:-step],q[:-step])],False)
            r1=g([min(R,max(u,y+2-h)) for u,y in zip(rh[step:],q[step:])],True)
            visit(prefix+(m,),(d0,r0,d1,r1),w)
    q=grids[0]
    visit((),([max(0,R-y-2) for y in q],[0]*len(q),[R-y for y in q],[0]*len(q)),0)
    return data


def losses(data):
    sums=[0]*n1
    prev=list(powers(J0*(S//G),n1))
    for j in range(J0,J1):
        x,y=j*(S//G),(j+1)*(S//G)
        nxt=list(powers(y,n1))
        probs={(): (S,S)}
        for a in range(3):
            col=[0]*(K+1)
            for key,(lo,hi) in probs.items():
                for t in range(K+1-sum(key)):
                    src=key+(t,)+(0,)*(2-a)
                    dst=key+(t+1,)+(0,)*(2-a)
                    u=min(data[dst][j-J0][2:])
                    v=min(data[src][j-J0][:2])
                    col[t]+=(u-v)*(hi if u>=v else lo)
            col=[up(z,R) for z in col]
            vl=vh=0
            for i in range(cuts[a],cuts[a+1]):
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
            if a<2:
                nxtprobs={}
                pl,ph=expbox(-vh)[0],expbox(-vl)[1]
                for k in range(K+1):
                    for key,(lo,hi) in probs.items():
                        if sum(key)+k<=K:
                            nxtprobs[key+(k,)]=(pl*lo//S,up(ph*hi,S))
                    pl=pl*vl//((k+1)*S)
                    ph=up(ph*vh,(k+1)*S)
                probs=nxtprobs
        prev=nxt
    assert min(sums)>0
    loss=[up(v*2*10**8,(S-xi_hi[d])*G) for v,(_,_,d) in zip(sums,M)]
    print("Largest losses on the mesh in units of 10^-8",
          *(max(loss[l:h]) for l,h in zip(cuts,cuts[1:])))
    return loss


def late(data):
    totals=[0]*len(M)
    assert all(5<=d<=10 for _,_,d in M[n1:])
    for j in range(G//10,11*G//20):
        x,y=j*(S//G),(j+1)*(S//G)
        q=cdf((32*S+837*x)//116)
        probs=list(zip(powers(x),powers(y)))
        W=sum(up(raw*ab[1],S) for (ab,cd),(_,raw,_) in zip(probs,lists[:n1]))
        prefix={(): S}
        for l,h in zip(cuts,cuts[1:]):
            w=sum(lists[i][1]*probs[i][1][0]//S for i in range(l,h))
            nxt={}
            v=S
            for t in range(5):
                for key,p in prefix.items():
                    if sum(key)+t<=4:
                        nxt[key+(t,)]=p*v//S
                v=v*w//(S*(t+1))
            prefix=nxt
        cut=[[0]*26 for _ in range(11)]
        for (k,l,m),prob in prefix.items():
            if not k+l+m:continue
            w=3*(k+l)+4*m
            hp=xi_hi[w]
            lo,hi=data[k,l,m][j-J0][:2]
            lo*=S//R
            hi*=S//R
            for t in [0]+list(range(5,26)):
                yl,yh=xi_lo[w+t],xi_hi[w+t]
                left=lo-max(0,hp-yl) if t else lo
                if left<=0 or hi<=0:continue
                for d in range(5,11):
                    room=yl*(S-xi_hi[d])//S-max(yh-q,0)
                    cut[d][t]+=prob*max(0,min(left,hi,room))//S
        # Prior ordinary generating coefficients omit exp(-W),
        # which enters the integral separately.
        prior=[S]+[0]*25
        for i in range(n1,len(M)):
            L,raw,m=lists[i]
            d=M[i][2]
            W+=up(raw*probs[i][0][1],S)
            exponent=min((4*T-L)*x,(4*T-L)*y)//T-up(y*y,2*S)-W
            w=raw*probs[i][1][0]//S
            val=sum(cut[d][t]*prior[t] for t in range(26))//S
            # Two current hits contribute the sum at t and t+d.
            shift=sum(cut[d][d+t]*prior[t] for t in range(26-d))//S
            val+=w*(val+shift)//(2*S)
            totals[i]+=2*expbox(exponent)[0]*val//(S-xi_lo[d])
            for t in range(25,d-1,-1):
                v=w
                for k in range(1,t//d+1):
                    prior[t]+=v*prior[t-k*d]//S
                    v=v*w//(S*(k+1))
    out=[v*10**8//(G*S) for v in totals]
    print("Minimum recovered late increment in units of 10^-8",min(out[n1:]))
    return out


def tail(d):
    assert d in (3,4)
    assert K==7 and J0*10==-4*G and J1*10==7*G
    bounds=[(8,F('1.45')),(10,F('1.34')),(12,F('1.24')),(16,F('1.06')),
            (20,F('.95')),(24,F('.82')),(32,F('.63')),(40,F('.46')),(60,F('.17'))]
    assert all(tailupper(z)<xi**(d*t) for t,z in bounds)
    assert F('.116')**2<s*s-a*a<F('.117')**2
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
            if start or j<-400 or j>=700:
                val=4*(1-r)+r*y-a*z
                v=min(u,(1-xi**(d*t))*tailupper(val/(F('.116') if val>=0 else F('.117'))))
                large+=rest[start]*v/(1000*S)
            start=t
        large+=rest[start]*u/(1000*S)
    term=2*F('1.035')*large/(1-xi**d)
    print('Omitted cost in units of 10^-8 for weight',d,'is at most',int(term*10**8)+1)
    return int(term*10**8)+1

def check_small(stage):
    early=stage<2
    u=sizes[stage]
    sl,sh=[(F('.116'),F('.117')),(F('.100'),F('.101')),(F('.077'),F('.078'))][stage]
    assert sl**2<s*s-u*u<sh**2
    assert all(d==3 for _,_,d in M[:32])
    assert sum(w for L,w,m in lists[:32])<355*S//1000
    assert upper(F('.26')**2/2)<F('1.035')
    assert tailupper(F(-3,2))<F('.07')
    assert F('.93')*F('.99')>F('.92')
    assert all(378*T//100<=L<=395*T//100 for L,w,m in lists[:n1])
    assert all(d==4 for _,_,d in M[32:n1])
    assert sum(w for L,w,m in lists[:n1])<904*S//1000
    assert tailupper(F('2.08'))<xi**8
    assert F('.116')**2<s*s-a*a<F('.117')**2
    # Lower bound for the signed price at size two.
    def sign(x):
        t=u*F('2.08')-4*(1-r)-r*x
        return 2*cdf(t*S//(sh if t>=0 else sl))-S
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
    print("Size-two balance lower in millionths", stage+1,int((sm/(G*S)-tail)*10**6))
    assert sm/(G*S)-tail>F('.16')
    events=[(3,4,30),(5,15,-40),(16,60,-145),(61,300,-340),(301,1200,-640),(1201,None,-1160)]
    if early:
        events=[(3,6,-100),(7,60,-200),(61,300,-320),(301,1200,-530),(1201,None,-1020)]
    worst=100
    for j,k,t0 in events:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+sh*F(3,2))/u)
        assert q<(xi**(degree[stage]*k) if k else xi**16000/100)
        z=(F('.355') if early else F('.904'))*upper(max(-F('3.78')*t,-F('3.95')*t))
        A=F('3.78')*j-4
        slope=A+t-F('3.95')*z
        assert slope>0
        def term(l):
            p,v=F(l,500),F(l+1,500)
            y=(A+t)*p-v*v/2-z*(upper(F('3.95')*v)-1)
            return lower(min(y,2))
        ratio=slope*sum(term(l) for l in range(400))/500
        assert ratio>F('1.5')
        worst=min(worst,ratio)
    print("Multiple-hit ratio in hundredths",stage+1,int(worst*100))


if __name__=='__main__':
    check_cost()
    check_eta()
    for stage in range(3):
        check_small(stage)
    check_large()
    verify_errors()
    cost={d:tail(d) for d in (3,4)}
    assert cost[3]<=1754 and cost[4]<=11091
    check_balances()
    base=check_integrals()
    data=prices()
    loss=losses(data)
    gain=late(data)
    result=[min(base[i]-loss[i] for i in range(l,h))-cost[d]
            for l,h,d in zip(cuts,cuts[1:],degree)]
    result.append(min(base[i]+gain[i] for i in range(n1,len(M))))
    print('Least net sums in units of 10^-8, by group',*result)
    assert min(result)>400
