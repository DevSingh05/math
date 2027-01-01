"""Five nested selector segments. Run with assertions enabled."""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
T = 10**7
M = [
    (38219600, 72099185393471214, 2),
    (38312898, 75573203885563572, 2),
    (38383904, 79031849075392007, 2),
    (38446222, 82474079114568033, 2),
    (38503556, 85898940719867605, 2),
    (38557623, 89305554680749530, 2),
    (38609386, 92693112638804324, 2),
    (38659445, 96060872256926626, 2),
    (38708204, 99408153998764201, 2),
    (38755949, 102734344349269166, 2),
    (38802889, 106038881322216439, 2),
    (38849181, 109321264121858217, 2),
    (38894947, 112581043481269771, 2),
    (38940282, 115817823272624763, 2),
    (38284708, 82687138862883229, 2),
    (38311220, 84902984588956532, 2),
    (38337926, 87102235793377614, 2),
    (38364820, 89284752650382696, 2),
    (38391893, 91450427773785117, 2),
    (38419139, 93599181742551021, 2),
    (38446552, 95730967575223781, 2),
    (38474126, 97845767374105616, 2),
    (38501855, 99943587850833161, 2),
    (38529734, 102024465919408089, 2),
    (38557758, 104088464221772614, 2),
    (38585921, 106135670009203353, 2),
    (38614221, 108166195142311395, 2),
    (38642651, 110180176091042230, 2),
    (38671209, 112177772816069682, 2),
    (38699889, 114159164294371454, 2),
    (38728689, 116124555230865789, 2),
    (38757605, 118074165990956563, 2),
    (38351538, 91136459637565311, 3),
    (38380071, 92593629781243279, 3),
    (38408693, 94039411661819872, 3),
    (38437400, 95474029544658257, 3),
    (38466192, 96897722136451858, 3),
    (38495067, 98310739187264180, 3),
    (38524025, 99713342340018933, 3),
    (38553063, 101105802582029988, 3),
    (38582182, 102488404492451311, 3),
    (38611379, 103861440295847111, 3),
    (38640654, 105225211561171617, 3),
    (38670006, 106580030900749284, 3),
    (38699434, 107926218572314671, 3),
    (38728937, 109264101629522315, 3),
    (38758515, 110594016470417077, 3),
    (38788167, 111916307987943848, 3),
    (38817893, 113231325322497550, 3),
    (38847692, 114539426958863210, 3),
    (38476076, 92798372644149805, 4),
    (38504392, 93836069916162581, 4),
    (38532778, 94869115881770355, 4),
    (38561233, 95897816091313507, 4),
    (38589759, 96922478817184342, 4),
    (38618354, 97943419817418213, 4),
    (38647020, 98960955530563543, 4),
    (38675756, 99975408519785766, 4),
    (38704563, 100987103389789420, 4),
    (38733441, 101996368828356999, 4),
    (38762391, 103003536925836033, 4),
    (38791412, 104008943175139169, 4),
    (38820507, 105012926471744076, 4),
    (38849675, 106015829113693314, 4),
    (38878917, 107017995440568698, 4),
    (38908234, 108019773875029918, 4),
    (38937626, 109021515561788717, 4),
    (38967094, 110023575048121942, 4),
    (38996640, 111026310283871403, 4),
    (38551602, 184641848361591123, 5),
    (38605247, 186298513613052632, 5),
    (38658764, 187958090497356854, 5),
    (38712170, 189621189156362981, 5),
    (38765484, 191288421975098809, 5),
    (38818722, 192960413676019347, 5),
    (38871899, 194637787859995475, 5),
    (38925029, 196321179343740953, 5),
    (38978127, 198011226308722448, 5),
    (39031206, 199708571422743837, 5),
    (39084277, 201413868569451966, 5),
    (39137353, 203127776118831003, 5),
    (39190444, 204850956927202270, 5),
    (39243563, 206584086188314130, 5),
    (39296718, 208327841339083921, 5),
    (39349921, 210082913275440441, 5),
    (39403180, 211849996258065309, 5),
    (39456506, 213629795763483254, 5),
    (39509907, 215423026240893338, 5),
    (39563392, 217230411112168931, 5),
    (39616971, 219052683893442465, 5),
    (39670651, 220890587073520222, 5),
    (39724441, 222744876600220655, 5),
    (39778350, 224616316272451937, 5),
    (39832386, 226505685591302442, 5),
    (39886556, 228413773030535168, 5),
    (39940868, 230341381644508815, 5),
    (39995331, 232289325703425249, 5),
    (40049953, 234258438544419393, 5),
    (40104741, 236249561355716031, 5),
    (40159703, 238263556635641950, 5),
    (40214846, 240301299219951148, 5),
    (40270180, 242363681889746266, 5),
    (40325711, 244451614249894735, 5),
    (40468687, 66075767322480365, 6),
    (40486440, 66649746073863721, 6),
    (40504318, 67231333671919008, 6),
    (40522324, 67820794915931935, 6),
    (40540459, 68418400616522738, 6),
    (40558725, 69024427595646182, 6),
    (40577124, 69639158686591562, 6),
    (40595657, 70262883034549417, 6),
    (40614327, 70895897599445138, 6),
    (40633135, 71538505653105404, 6),
    (40652084, 72191018582658491, 6),
    (40671176, 72853755289400796, 6),
    (40690413, 73527042489363668, 6),
    (40709798, 74211216216146844, 6),
    (40729332, 74906620618651801, 6),
    (40749019, 75613609463915160, 6),
    (40768860, 76332546137108836, 6),
    (40788860, 77063803942106643, 6),
    (40809019, 77807767003184610, 6),
    (40829342, 78564829964454141, 6),
    (40849830, 79335399492695630, 6),
    (40870488, 80119893375658480, 6),
    (40891317, 80918742626027901, 6),
    (40912322, 81732391180858379, 6),
    (40933506, 82561295901573651, 6),
    (40954871, 83405928377367021, 6),
    (40976422, 84266774925201338, 6),
    (40998162, 85144337491509256, 6),
    (41020094, 86039133351626429, 6),
    (41042223, 86951697814892071, 6),
    (41064553, 87882582721815375, 6),
    (41087087, 88832359149176015, 6),
    (41109831, 89801616808890596, 6),
    (41132787, 90790965550846475, 6),
    (41246877, 78776977614701318, 7),
    (41270021, 79662089963866682, 7),
    (41293387, 80566125461200413, 7),
    (41316982, 81489684554982197, 7),
    (41340810, 82433389617075817, 7),
    (41364876, 83397885974627207, 7),
    (41389186, 84383841910064534, 7),
    (41413745, 85391950982418721, 7),
    (41438558, 86422932801097163, 7),
    (41463633, 87477534057581653, 7),
    (41488974, 88556529815051119, 7),
    (41514588, 89660725313853123, 7),
    (41540481, 90790957519051066, 7),
    (41566660, 91948095636273207, 7),
    (41593132, 93133043690957834, 7),
    (41619903, 94346742333824861, 7),
    (41646982, 95590170130498489, 7),
    (41674376, 96864345624903377, 7),
    (41702092, 98170329660585153, 7),
    (41730139, 99509227444106752, 7),
    (41758525, 100882190608444475, 7),
    (41787259, 102290419534308652, 7),
    (41816349, 103735166961086948, 7),
    (41845805, 105217739534391415, 7),
    (41875637, 106739500901152790, 7),
    (41905855, 108301875320563702, 7),
    (41936468, 109906351275021950, 7),
    (41967487, 111554483533526654, 7),
    (41998924, 113247898052244145, 7),
    (42030791, 114988295843375668, 7),
    (42063098, 116777456844025218, 7),
    (42095858, 118617244300916376, 7),
    (42129084, 120509610444731716, 7),
    (42242706, 107272543310619500, 8),
    (42276639, 109027844565307036, 8),
    (42311073, 110834845433356342, 8),
    (42346025, 112695613519717535, 8),
    (42381509, 114612319459376546, 8),
    (42417542, 116587243469703756, 8),
    (42454140, 118622782128745974, 8),
    (42491320, 120721454927575047, 8),
    (42529101, 122885913308010468, 8),
    (42567501, 125118946989024882, 8),
    (42606540, 127423495263897356, 8),
    (42646238, 129802654682277238, 8),
    (42686617, 132259689895451245, 8),
    (42727699, 134798045631325550, 8),
    (42769507, 137421357313749725, 8),
    (42812066, 140133465296929634, 8),
    (42855400, 142938427744181753, 8),
    (42899537, 145840536443947491, 8),
    (42944504, 148844332625807492, 8),
    (42990330, 151954625035926623, 8),
    (43037046, 155176508464384601, 8),
    (43084684, 158515385209767126, 8),
    (43133277, 161976986995642642, 8),
    (43182860, 165567399372412993, 8),
    (43233471, 169293088830480518, 8),
    (43357148, 154097475540898054, 9),
    (43409623, 157672517467685155, 9),
    (43463239, 161387508284633026, 9),
    (43518040, 165249838274357749, 9),
    (43574074, 169267390941166510, 9),
    (43631390, 173448582621605210, 9),
    (43690042, 177802406116381361, 9),
    (43750084, 182338478544731160, 9),
    (43811575, 187067094627643412, 9),
    (43874577, 191999283791390049, 9),
    (43939157, 197146874710600866, 9),
    (44005383, 202522564676989241, 9),
    (44073330, 208139998418309471, 9),
    (44143075, 214013853552583818, 9),
    (44214702, 220159934487217839, 9),
    (44288299, 226595279789723014, 9),
    (44363960, 233338277199053023, 9),
    (44441786, 240408795526716249, 9),
    (44521884, 247828328018808325, 9),
    (44649881, 115721542177320823, 10),
    (44692428, 119428943737037036, 10),
    (44736321, 123328729168773670, 10),
    (44781630, 127434396300481961, 10),
    (44828431, 131760643861372368, 10),
    (44876804, 136323501466527864, 10),
    (44926835, 141140476623311313, 10),
    (44978617, 146230720762131425, 10),
    (45032251, 151615217295413951, 10),
    (45087843, 157316995254776734, 10),
    (45145510, 163361372784615020, 10),
    (45205378, 169776234679275957, 10),
    (45267583, 176592349698436796, 10),
    (45332273, 183843735124790734, 10),
    (45399608, 191568075208910702, 10),
    (45469763, 199807204697445145, 10),
    (45542928, 208607666820287416, 10),
    (45619312, 218021361848255784, 10),
    (45699142, 228106300967437854, 10),
    (45782668, 238927487043277084, 10),
    (45870166, 250557945941065714, 10),
    (45961939, 263079939806691665, 10),
    (46058321, 276586398353790538, 10),
    (46159685, 291182615217560397, 10),
    (46266443, 306988265902159184, 10),
    (46379054, 324139819413992937, 10),
    (46498032, 342793432148841048, 10),
    (46623954, 363128439271277086, 10),
    (46753682, 364102557250380695, 10),
    (46883598, 364102557250380695, 10),
    (47013543, 364102557250380695, 10),
    (47143528, 364102557250380695, 10),
    (47273566, 364102557250380695, 10),
    (47403670, 364102557250380695, 10),
    (47517408, 272064732490167539, 10),
]
lists = [(L,435**10*m*S//10**45,(435**10-434**d*435**(10-d))*m*S//10**45)
         for L,m,d in M]
assert len(lists)==len(M)==249
assert all(381*T//100<=L<=493*T//100 and 2<=d<=10 for L,m,d in M)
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
    assert 1+2/(1-xi**2)*F('.06')*F('3.7')<98
    assert F('8.57')*upper(F('4.93')*F('.15'))<19
    assert 98*upper(F('.512')+19*F('.046'))<400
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
    quad=2*(400*F('1.09')*F('.05')**8+2*F('14.93')*F('.06')**8)/F('.94')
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
        for j in range(2,min(k+1,d)):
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

a,b,c=F('.076'),F('.095'),F('.110')
cuts=[0,14,32,50,69]
for start,stop,target in zip(cuts,cuts[1:],(32,44,45,47)):
    assert abs(sum(raw for L,raw,m in lists[start:stop])-target*S//100)<S//10**12
sizes=[a,b,c,F('.123'),s]
degree=[2,2,3,4]
n1=69
assert cuts[-1]==n1 and all(u<v for u,v in zip(sizes,sizes[1:]))

def check_eta():
    xs=list(map(F,['-2.60509671740','-2.46343148349', '-2.35893460473', '-2.27538150032', '-2.20536986934', '-2.14487555092', '-2.09145806309', '-2.04352146315', '-1.99996270492']))
    for d in range(2,11):assert tailupper(xs[d-2])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    roots=[F(isqrt(int(S*S*(1-u*u))),S) for u in sizes]
    assert all(z>0 and z*z<=1-u*u for z,u in zip(roots,sizes))
    ls=[(F(L,T),F(raw,S),xs[d-2]) for (L,raw,m),(_,_,d) in zip(lists,M)]
    linear=0
    for i,(l,raw,x) in enumerate(ls):
        j=sum(i>=cut for cut in cuts[1:])
        y=(x-sizes[j]*(4+r*l))/roots[j]
        assert y<0
        linear+=raw*lower(expo(l))*F(cdf(y*S//1),S)
    quad=sum(raw*n*upper(expo(l+k)) for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-25',int((linear-quad)*10**25))
    assert linear-quad>F('6.1752309e-17')

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('6.1752309e-17')
    q=p-(p-Box(1)/2**78)/(32*(1-eta))
    previous=p-(p-Box(1)/2**78)/(32*(1-Box('6.1606414e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    low=Box('0.23826376374314652442362625184414661')
    print("Gap to the lower estimate",(q-low).fmt(43))
    assert q-low<Box('3.590279e-17')
    assert q<Box('.238263763743146560326415')
    assert previous-q>Box('1.12133e-21')


G=8000
K=7
J0,J1=-4*G//10,7*G//10
H=11*G//20
R=10**13
assert G%20==0 and S%(G*T)==0 and S%R==0 and R<=10**13
def convolver(var,H=H):
    # Trapezoidal sum at the displacement nodes. See the proof for
    # the third-order bound with one derivative jump.
    vv=var/(r*r)
    sg=F(isqrt(int(S*S*vv)),S)
    assert F('.055')<sg and sg*sg<=vv<=(sg+F(1,S))**2<F('.062')**2
    assert G==8000 and H==4400 and K==7 and R==10**13
    assert tailupper(F('1.4'))<xi**32 and c2*5<2*S
    assert r*F('.4')/a<6 and r*F('.4')*upper(-F('1.4')**2/2)/a<2
    assert 2*tailupper(-F('.55')/F('.062'))<F('1e-12')
    assert (F(16,12*G**2)+F(50000,48*G**3))<F('2.6e-8')
    # Gaussian derivative norms and one possible clipping break.
    assert 1<F('.055')*19 and 2<F('.055')**4*470**2 and 6<F('.055')**6*14800**2
    assert F('.4')<8*F('.055') and F('.4')<133*F('.055')**2
    assert 6*19<200 and 6*470<5000
    assert 8*400+2*133*12+14800+3*6*470+3*200*19+5000<50000
    # Bound the coefficients directly, each within two units.
    def weight(j):
        y=-F(j*j,2*G*G)/vv
        u=R*c1*lower(y)//(S*G*(sg+F(1,S)))
        assert 0<=u and R*c2*upper(y)/(S*G*sg)<u+2
        return u
    masses=[weight(j) for j in range(-H,H+1)]
    error=26*R//10**9
    extra=2*len(masses)+R//10**12
    # Base 10^27. Decimal is used only for exact integer products.
    from decimal import Decimal, Context, Inexact, Rounded
    ctx=Context(prec=2_000_000,Emax=2_000_000,traps=[Inexact,Rounded])
    assert R*sum(masses)<10**27 and max(masses)<10**27
    def pack(x):
        return Decimal(''.join(str(y).zfill(27) for y in x))
    w=pack(reversed(masses))
    def conv(x,high):
        assert min(x)>=0 and max(x)<=R
        raw=ctx.multiply(pack(x),w)
        assert raw.is_finite() and raw.same_quantum(Decimal(1))
        data=str(raw).zfill((len(x)+2*H)*27)
        assert len(data)==(len(x)+2*H)*27
        bias=(R*(error+extra)+R-1) if high else -R*error
        return [max(0,min(R,(int(data[27*j:27*j+27])+bias)//R))
                for j in range(2*H,len(x))]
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
    # For the late gains only, use opposite endpoints of each x interval.
    data={}
    grids=[]
    kernels=[]
    for j,u in enumerate(sizes[:-1]):
        grids.append([cdf((4*(1-r)+r*F(x,G))*S//u)//(S//R)
                      for x in range(J0-(4-j)*H,J1+(4-j)*H+1)])
        kernels.append(convolver(sizes[j+1]**2-u*u))
    def visit(prefix,bounds,weight):
        j=len(prefix)
        if j==4:
            assert all(len(v)==J1-J0+1 for v in bounds)
            data[prefix]=list(zip(*bounds))
            return
        dl,rl,dh,rh=bounds
        q=grids[j]
        assert len(q)==len(dl)==len(rl)==len(dh)==len(rh)
        g=kernels[j]
        top=xi**weight*R//1
        for m in range(K+2-sum(prefix)):
            w=weight+degree[j]*m
            h=xi**w*R//1
            gap=top-h
            d0=g([max(0,y-gap-1) for y in dl],False)
            d1=g([min(R,max(0,y-gap+1)) for y in dh],True)
            r0=g([max(u,y-h-1) for u,y in zip(rl,q)],False)
            r1=g([min(R,max(u,y+2-h)) for u,y in zip(rh,q)],True)
            visit(prefix+(m,),(d0,r0,d1,r1),w)
    q=grids[0]
    visit((),([max(0,R-y-2) for y in q],[0]*len(q),[R-y for y in q],[0]*len(q)),0)
    return data


def losses(data):
    sums=[0]*n1
    for j in range(J0,J1+1):
        x=j*(S//G)
        nxt=list(powers(x,n1))
        mult=1 if j in (J0,J1) else 2
        probs={(): (S,S)}
        for a in range(4):
            col=[0]*(K+1)
            for key,(lo,hi) in probs.items():
                for t in range(K+1-sum(key)):
                    src=key+(t,)+(0,)*(3-a)
                    dst=key+(t+1,)+(0,)*(3-a)
                    u=min(data[dst][j-J0][2:])
                    v=min(data[src][j-J0][:2])
                    col[t]+=(u-v)*(hi if u>=v else lo)
            col=[up(z,R) for z in col]
            vl=vh=0
            for i in range(cuts[a],cuts[a+1]):
                L,w,m=lists[i]
                ml=w*nxt[i][0]//S
                mh=up(w*nxt[i][1],S)
                low=integrated_low(vl,ml,vh+mh)
                high=integrated_high(vh,mh,vl+ml)
                t=sum(c*(v if c>=0 else u) for c,u,v in zip(col,low,high))
                assert (x*x)%(2*S)==0 and x%T==0
                f,e=expbox((4*T-L)*x//T-x*x//(2*S))
                sums[i]+=mult*up(t*(e if t>=0 else f),S*S)
                vl+=ml
                vh+=mh
            if a<3:
                nxtprobs={}
                pl,ph=expbox(-vh)[0],expbox(-vl)[1]
                for k in range(K+1):
                    for key,(lo,hi) in probs.items():
                        if sum(key)+k<=K:
                            nxtprobs[key+(k,)]=(pl*lo//S,up(ph*hi,S))
                    pl=pl*vl//((k+1)*S)
                    ph=up(ph*vh,(k+1)*S)
                probs=nxtprobs
    assert min(sums)>0
    loss=[up(v*10**8,(S-xi_hi[d])*G) for v,(_,_,d) in zip(sums,M)]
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
        for key,prob in prefix.items():
            if not sum(key):continue
            w=sum(e*k for e,k in zip(degree,key))
            hp=xi_hi[w]
            lo,hi=data[key][j+1-J0][0],data[key][j-J0][1]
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


# Cumulative mass bounds, comparator masses on x>=0, displacement
# brackets before division by r, then cut positions in thousandths.
mass_bounds=list(map(F,['.33','.77','1.22','1.69']))
right_bounds=list(map(F,['.34','.79','1.25','1.73']))
spread=[(F('.114'),F('.115')),(F('.099'),F('.100')),(F('.082'),F('.083')),(F('.060'),F('.061'))]
early_events=[(3,6,-70),(7,60,-180),(61,300,-320),(301,1200,-540),(1201,None,-1060)]
events=[early_events,[(3,6,-10)]+early_events[1:],
        [(3,4,45),(5,15,-40),(16,60,-145),(61,300,-340),(301,1200,-650),(1201,None,-1200)],
        [(3,3,107),(4,4,90),(5,15,-40),(16,60,-145),(61,300,-340),(301,1200,-650),(1201,None,-1230)]]

def outer_error():
    # Two derivatives of the joint Poisson probabilities, summed in absolute value.
    assert F('1.69')*upper(F('3.91')*F('.4'))<F('8.7')
    assert 16*F('8.7')<12**2 and 3*16*F('8.7')<418
    # Derivatives of the baseline clip vanish below .15. On [.15,.70]
    # the first derivative sum for the Poisson probabilities is below 5.
    # This covers zero preceding hits, when the clip has no upper break.
    assert K==7 and max(degree)*(K+1)==32 and min(degree)==2
    assert rate(F('.15'))<xi**32 and all(2<=e<=4 for e in degree)
    assert tailupper(F('1.4'))<xi**32
    assert F('.4')*r/s*upper(-F('1.4')**2/2)<F('1.2') and F('.4')*(r/s)**2<21
    assert F('1.69')*upper(-F('3.82')*F('.15'))<F('1.02') and upper(F('1.02'))<F('2.8')
    assert 16*F('1.02')<5**2
    # Smoothed clip, normalized by the retention probability.
    assert min(lo for lo,hi in spread)>=F('.060')
    assert F('.06')*17>1 and F('.06')**4*400**2>2 and (1-xi**2)*218>1
    smooth=F('1.1')*(1+24+418+26*17+400)
    clip=218*(F('.55')*(12*F('1.2')+21)+2*F('1.2')*F('2.8'))
    assert 2*F('1.035')*(smooth+clip)/(8*G**2)<F('3e-5')
    return 3000

def tail(stage):
    d=degree[stage]
    sl,sh=spread[stage]
    b=sizes[stage]
    assert d in (2,3,4)
    assert K==7 and J0*10==-4*G and J1*10==7*G
    bounds=[(8,F('1.45')),(10,F('1.34')),(12,F('1.24')),(16,F('1.06')),
            (20,F('.95')),(24,F('.82')),(32,F('.63')),(40,F('.46')),(60,F('.17'))]
    assert all(tailupper(z)<xi**(d*t) for t,z in bounds)
    assert max(tailupper((4*(1-r)-r)/s),tailupper(-(4*(1-r)+r)/s))<F('3e-12')
    large=F(1,10**11)
    for j in range(-1000,1000):
        x,y=F(j,1000),F(j+1,1000)
        V=mass_bounds[stage]*upper(max(-F('3.82')*x,-F('3.91')*x))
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
                val=4*(1-r)+r*y-b*z
                v=min(u,(1-xi**d)*tailupper(val/(sl if val>=0 else sh)))
                large+=rest[start]*v/(1000*S)
            start=t
        large+=rest[start]*u/(1000*S)
    term=2*F('1.035')*large/(1-xi**d)
    print('Omitted cost in units of 10^-8 for group',stage+1,'is at most',int(term*10**8)+1)
    return int(term*10**8)+1

def check_small(stage):
    u=sizes[stage]
    sl,sh=spread[stage]
    assert sl**2<s*s-u*u<sh**2
    assert all(d==2 for _,_,d in M[:32])
    left,right=mass_bounds[stage],right_bounds[stage]
    assert sum(w for L,w,m in lists[:cuts[stage+1]])<left*S
    assert all(d==degree[stage] for L,m,d in M[cuts[stage]:cuts[stage+1]])
    assert upper(F('.26')**2/2)<F('1.035')
    assert tailupper(F(-3,2))<F('.07')
    assert F('.93')*F('.99')>F('.92') and F('.84')*F('1.22')>1
    assert all(382*T//100<=L<=391*T//100 for L,w,m in lists[:n1])
    assert all(d==3 for _,_,d in M[32:50]) and all(d==4 for _,_,d in M[50:n1])
    # Lower sums for the uniform distribution on the minimal clip interval.
    zs=[2200] if stage<3 else [2091,2117,2145,2174,2205,2239,2275,2315]
    h=xi**degree[stage]
    for j,z in enumerate(zs):
        assert tailupper(F(z,1000))<h*h+j*(h-h*h)/len(zs)
    def sign(x):
        sm=0
        for z in zs:
            t=u*F(z,1000)-4*(1-r)-r*x
            sm+=cdf(t*S//(sh if t>=0 else sl))
        return 2*sm//len(zs)-S
    assert sign(F('-.8'))>0
    assert right*F('3.82')>left*F('3.91')
    G=1000
    sm=0
    for j in range(-800,2000):
        x,y=F(j,G),F(j+1,G)
        B,L=(left,F('3.91')) if j<0 else (right,F('3.82'))
        h=sign(y)
        if h>0:
            term=lower(-F('3.64')*y-max(x*x,y*y)/2+B*(1-upper(-L*x)))
        else:
            term=upper(-F('3.64')*x-min(x*x,y*y)/2+B*(1-lower(-L*y)))
        sm+=h*term
    tail=upper(-F('3.64')*2-2+right)/F('3.64')
    print("Size-two balance lower in millionths", stage+1,int((sm/(G*S)-tail)*10**6))
    assert sm/(G*S)-tail>F('.005')
    worst=100
    assert events[stage][0][0]==3 and events[stage][-1][1] is None
    assert all(k+1==j for (_,k,_),(j,_,_) in zip(events[stage],events[stage][1:]))
    for j,k,t0 in events[stage]:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+sh*F(3,2))/u)
        assert q<(xi**(degree[stage]*k) if k else xi**16000/100)
        z=left*upper(max(-F('3.82')*t,-F('3.91')*t))
        A=F('3.82')*j-4
        slope=A+t-F('3.91')*z
        assert slope>0
        def term(l):
            p,v=F(l,500),F(l+1,500)
            y=(A+t)*p-v*v/2-z*(upper(F('3.91')*v)-1)
            return lower(min(y,2))
        ratio=slope*sum(term(l) for l in range(400))/500
        assert ratio>F('1.22')
        worst=min(worst,ratio)
    print("Multiple-hit ratio in hundredths",stage+1,int(worst*100))


if __name__=='__main__':
    check_cost()
    check_eta()
    for stage in range(4):
        check_small(stage)
    check_large()
    verify_errors()
    error=outer_error()
    print("Outer trapezoidal error bound in units of 10^-8",error)
    cost=[tail(j) for j in range(4)]
    assert max(cost)<=450
    check_balances()
    base=check_integrals()
    data=prices()
    loss=losses(data)
    gain=late(data)
    result=[min(base[i]-loss[i] for i in range(l,h))-cost[j]-error
            for j,(l,h) in enumerate(zip(cuts,cuts[1:]))]
    result.append(min(base[i]+gain[i] for i in range(n1,len(M))))
    print('Least net sums in units of 10^-8, by group',*result)
    assert min(result)>400
