"""Three nested groups of selector coordinates. Run with assertions enabled."""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
T = 10**7
M = [
    (38109491, 26822812120228470, 3),
    (38171099, 28115239278830329, 3),
    (38218590, 29401947160632563, 3),
    (38260403, 30682548170360284, 3),
    (38298903, 31956687661332295, 3),
    (38335198, 33224038543873035, 3),
    (38369916, 34484300087181894, 3),
    (38403451, 35737196122137198, 3),
    (38436067, 36982473843165527, 3),
    (38467954, 38219905006372394, 3),
    (38499251, 39449280537954190, 3),
    (38530063, 40670414128590219, 3),
    (38560472, 41883138639050660, 3),
    (38590542, 43087306699261908, 3),
    (38620325, 44282789510175893, 3),
    (38649865, 45469477442835422, 3),
    (38679195, 46647278241178157, 3),
    (38708346, 47816117022036614, 3),
    (38737341, 48975936275138168, 3),
    (38766201, 50126693466843689, 3),
    (38794944, 51268363436408903, 3),
    (38823585, 52400936598788372, 3),
    (38852138, 53524416548374136, 3),
    (38880613, 54638823054322408, 3),
    (38909021, 55744189664292223, 3),
    (38937370, 56840563105380087, 3),
    (38965667, 57928003284119989, 3),
    (38993921, 59006583286483389, 3),
    (39022135, 60076388778813888, 3),
    (39050317, 61137515611565863, 3),
    (39078470, 62190073413696507, 3),
    (39106599, 63234180201077774, 3),
    (38353394, 48257900775872198, 4),
    (38376009, 49029490680580213, 4),
    (38398669, 49795050356849016, 4),
    (38421371, 50554698556006965, 4),
    (38444115, 51308561676248257, 4),
    (38466900, 52056771963370381, 4),
    (38489726, 52799467960589754, 4),
    (38512592, 53536793159094805, 4),
    (38535497, 54268898247124171, 4),
    (38558441, 54995937961257225, 4),
    (38581423, 55718071986045356, 4),
    (38604442, 56435465853643244, 4),
    (38627500, 57148289144546306, 4),
    (38650595, 57856715037775063, 4),
    (38673727, 58560921660322051, 4),
    (38696896, 59261091637336182, 4),
    (38720101, 59957409843044557, 4),
    (38743344, 60650066099646292, 4),
    (38766624, 61339252478418691, 4),
    (38789940, 62025165098979798, 4),
    (38813294, 62708003229657121, 4),
    (38836685, 63387968837671994, 4),
    (38860113, 64065265689508302, 4),
    (38883580, 64740102499621946, 4),
    (38907084, 65412688432284462, 4),
    (38930627, 66083236700108128, 4),
    (38954208, 66751961865152133, 4),
    (38977829, 67419081188369496, 4),
    (39001490, 68084814179791419, 4),
    (39025191, 68749382598527298, 4),
    (39048933, 69413010452764714, 4),
    (39072717, 70075923999769438, 4),
    (39096542, 70738350846254154, 4),
    (39120411, 71400521297825373, 4),
    (39144324, 72062667459352154, 4),
    (39168281, 72725023684781749, 4),
    (39192283, 73387826577139596, 4),
    (38584222, 59309143892975558, 5),
    (38604870, 59841284351128929, 5),
    (38625575, 60374360060162666, 5),
    (38646338, 60908567004852931, 5),
    (38667159, 61444101890508151, 5),
    (38688039, 61981165385364215, 5),
    (38708977, 62519957797390877, 5),
    (38729976, 63060683037219218, 5),
    (38751036, 63603546096278717, 5),
    (38772157, 64148753407063383, 5),
    (38793340, 64696515004728554, 5),
    (38814587, 65247042365494096, 5),
    (38835897, 65800548406644406, 5),
    (38857274, 66357250008391341, 5),
    (38878716, 66917364771479022, 5),
    (38900226, 67481114619845165, 5),
    (38921804, 68048722558225880, 5),
    (38943452, 68620415194018605, 5),
    (38965171, 69196422016749840, 5),
    (38986963, 69776975398075147, 5),
    (39008828, 70362310952045278, 5),
    (39030768, 70952667174840050, 5),
    (39052785, 71548286885832871, 5),
    (39074879, 72149415426260076, 5),
    (39097054, 72756303181083860, 5),
    (39119309, 73369203417395476, 5),
    (39141647, 73988374085745903, 5),
    (39164070, 74614076739347448, 5),
    (39186579, 75246579055936669, 5),
    (39209176, 75886151235113058, 5),
    (39231863, 76533070321532622, 5),
    (39254642, 77187617322778832, 5),
    (39277514, 77850079010693278, 5),
    (39300483, 78520747561109540, 5),
    (39421933, 66075767322480373, 6),
    (39444890, 66649746073863732, 6),
    (39467943, 67231333671919013, 6),
    (39491095, 67820794915931934, 6),
    (39514349, 68418400616522737, 6),
    (39537705, 69024427595646186, 6),
    (39561167, 69639158686591566, 6),
    (39584738, 70262883034549413, 6),
    (39608419, 70895897599445140, 6),
    (39632214, 71538505653105411, 6),
    (39656125, 72191018582658493, 6),
    (39680156, 72853755289400808, 6),
    (39704308, 73527042489363658, 6),
    (39728586, 74211216216146851, 6),
    (39752991, 74906620618651806, 6),
    (39777527, 75613609463915174, 6),
    (39802198, 76332546137108843, 6),
    (39827006, 77063803942106664, 6),
    (39851954, 77807767003184629, 6),
    (39877047, 78564829964454142, 6),
    (39902287, 79335399492695655, 6),
    (39927678, 80119893375658486, 6),
    (39953224, 80918742626027900, 6),
    (39978928, 81732391180858389, 6),
    (40004795, 82561295901573668, 6),
    (40030828, 83405928377367029, 6),
    (40057032, 84266774925201348, 6),
    (40083410, 85144337491509258, 6),
    (40109967, 86039133351626425, 6),
    (40136707, 86951697814892082, 6),
    (40163634, 87882582721815400, 6),
    (40190754, 88832359149176021, 6),
    (40218071, 89801616808890608, 6),
    (40245590, 90790965550846473, 6),
    (40357649, 78776977614701324, 7),
    (40385366, 79662089963866693, 7),
    (40413295, 80566125461200423, 7),
    (40441440, 81489684554982204, 7),
    (40469809, 82433389617075818, 7),
    (40498405, 83397885974627221, 7),
    (40527236, 84383841910064537, 7),
    (40556308, 85391950982418731, 7),
    (40585625, 86422932801097161, 7),
    (40615196, 87477534057581657, 7),
    (40645026, 88556529815051113, 7),
    (40675123, 89660725313853120, 7),
    (40705492, 90790957519051074, 7),
    (40736142, 91948095636273221, 7),
    (40767080, 93133043690957838, 7),
    (40798314, 94346742333824867, 7),
    (40829851, 95590170130498509, 7),
    (40861699, 96864345624903374, 7),
    (40893867, 98170329660585150, 7),
    (40926364, 99509227444106752, 7),
    (40959199, 100882190608444475, 7),
    (40992380, 102290419534308658, 7),
    (41025917, 103735166961086951, 7),
    (41059820, 105217739534391428, 7),
    (41094100, 106739500901152807, 7),
    (41128767, 108301875320563720, 7),
    (41163831, 109906351275021968, 7),
    (41199304, 111554483533526679, 7),
    (41235198, 113247898052244157, 7),
    (41271525, 114988295843375670, 7),
    (41308297, 116777456844025227, 7),
    (41345526, 118617244300916398, 7),
    (41383228, 120509610444731730, 7),
    (41495303, 107272543310619497, 8),
    (41533728, 109027844565307034, 8),
    (41572660, 110834845433356346, 8),
    (41612116, 112695613519717559, 8),
    (41652111, 114612319459376565, 8),
    (41692662, 116587243469703783, 8),
    (41733785, 118622782128745984, 8),
    (41775500, 120721454927575060, 8),
    (41817825, 122885913308010460, 8),
    (41860779, 125118946989024889, 8),
    (41904382, 127423495263897358, 8),
    (41948657, 129802654682277251, 8),
    (41993624, 132259689895451247, 8),
    (42039307, 134798045631325550, 8),
    (42085730, 137421357313749747, 8),
    (42132918, 140133465296929643, 8),
    (42180896, 142938427744181737, 8),
    (42229693, 145840536443947476, 8),
    (42279337, 148844332625807522, 8),
    (42329858, 151954625035926620, 8),
    (42381286, 155176508464384594, 8),
    (42433655, 158515385209767124, 8),
    (42486999, 161976986995642658, 8),
    (42541354, 165567399372412985, 8),
    (42596758, 169293088830480540, 8),
    (42719352, 154097475540898078, 9),
    (42776651, 157672517467685175, 9),
    (42835113, 161387508284633037, 9),
    (42894783, 165249838274357747, 9),
    (42955710, 169267390941166512, 9),
    (43017945, 173448582621605215, 9),
    (43081541, 177802406116381361, 9),
    (43146555, 182338478544731169, 9),
    (43213046, 187067094627643441, 9),
    (43281077, 191999283791390047, 9),
    (43350715, 197146874710600876, 9),
    (43422030, 202522564676989245, 9),
    (43495098, 208139998418309473, 9),
    (43569997, 214013853552583837, 9),
    (43646812, 220159934487217842, 9),
    (43725631, 226595279789723034, 9),
    (43806550, 233338277199053045, 9),
    (43889671, 240408795526716263, 9),
    (43975101, 247828328018808353, 9),
    (44123198, 230322065501077423, 10),
    (44213206, 237700954243912516, 10),
    (44305875, 245462747067864633, 10),
    (44401346, 253634308872545237, 10),
    (44499770, 262244894726702283, 10),
    (44601307, 271326408578257884, 10),
    (44706132, 280913695843041382, 10),
    (44814431, 291044873857946708, 10),
    (44926406, 301761706177107314, 10),
    (45042274, 313110027776698981, 10),
    (45162271, 325140229683336702, 10),
    (45286652, 337907811359862385, 10),
    (45415693, 351474012262201505, 10),
    (45549696, 365906537423187229, 10),
    (45688989, 381280390288725083, 10),
    (45833929, 397678835090145943, 10),
    (45984908, 415194507413205260, 10),
    (46142356, 433930705030728966, 10),
    (46306744, 454002888348364136, 10),
    (46478592, 475540433400604510, 10),
    (46658474, 498688684501159358, 10),
    (46847026, 523611369051141179, 10),
    (47044954, 550493446248191924, 10),
    (47253044, 579544483361176216, 10),
    (47472174, 611002672076697450, 10),
    (47703331, 645139628403676152, 10),
    (47947622, 682266152413908407, 10),
    (48206302, 722739177179183980, 10),
    (48472929, 724677976652190378, 10),
    (48740211, 724677976652190378, 10),
    (49007881, 724677976652190378, 10),
    (49276020, 724677976652190378, 10),
    (49544710, 724677976652190378, 10),
    (49814028, 724677976652190378, 10),
    (50049640, 541493916846660433, 10),
]
lists = [(L,435**10*m*S//10**45,(435**10-434**d*435**(10-d))*m*S//10**45)
         for L,m,d in M]
assert len(lists)==len(M)==249
assert all(368*T//100<=L<=501*T//100 and 3<=d<=10 for L,m,d in M)
assert all(100*L>=44*d*T and (d<5 or 100*L>=384*T) for L,m,d in M)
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
s,r=F(20200,163841),F(162591,163841)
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
groups=[(800, -157), (1300, -236), (2100, -332), (3200, -433), (4700, -542), (6700, -662), (9000, -777), (11000, -865), (13200, -953), (14800, -1011), (16200, -1060), (17300, -1097), (18100, -1123), (18660, -1141), (None, -1141)]
def check_large():
    assert cap(F('-.95'))<600
    assert upper(1)<F('2.72') and F('1.72')*600-1820 < -700
    assert tailupper(F('-4.95'))+upper(-700)<F(5,10**7)
    assert xi**18201*5/10**7<F(1,2**81)
    assert xi**460<F(7,20)
    n=0
    assert groups[-1][0] is None
    gaps=[]
    for end,u in groups:
        assert end is None or n<end<=18660
        t=F(u,1000)
        val=xi**(end or 18660)
        assert rate(t)<val,(n,float(rate(t)/val))
        A=max(F('3.68')*61,F('.44')*(n+1))-4
        z=cap(t)
        slope=A+t-F('5.01')*z
        assert slope>0,(n,float(slope))
        def interval(i):
            a,b=F(i,2000),F(i+1,2000)
            ex=(A+t)*a-b*b/2-z*(upper(F('5.01')*b)-1)
            return lower(min(ex,4))
        gap=slope*sum(interval(i) for i in range(300))/2000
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

    out=[[[0]*61 for _ in lists] for _ in range(2)]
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
    # Small marked weight gives six units back. Larger weights add .16 to A.
    rates=[[xi**(10*(j-1)-bonus) for j in range(61)] for bonus in [6,0]]
    for i in range(-8*G//10,2*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        short=expbox(-368*b//100)[0]
        long=expbox(-368*a//100)[1]
        q=rate(F(i+1,G))
        costs=[[0,0]+[2*int(S*max(0,min(1,(1-q/h[j])/(1-base))))-S for j in range(2,61)] for h in rates]
        gain=expbox(-16*b//100)[0]
        loss=expbox(-16*a//100)[1]
        for idx in range(len(lists)):
            x,y=right[idx][0],left[idx][1]
            u,v=right[idx][2],left[idx][3]
            low=expbox(4*b-b*b//(2*S)-y)[0]*right[idx][4]//S
            high=up(expbox(4*a-a*a//(2*S)-x)[1]*left[idx][5],S)
            for k in range(2):
                scores=costs[k]
                lo=0
                poly=[0]*61
                for j in range(60,1,-1):
                    lo=scores[j]+(u if lo>=0 else v)*lo//(S*j)
                    poly[j]=lo
                l,h=(low,high) if k==0 else (low*gain//S,up(high*loss,S))
                acc=out[k][idx]
                for j in range(2,61):
                    l,h=l*short//S,up(h*long,S)
                    acc[j]+=poly[j]*(l if poly[j]>=0 else h)//S
        left=right
    assert F('8.57')*upper(-F('3.68')*2)<1
    assert 2*upper(-F('3.36')*2-2)*10**4<F('3.36')
    result=min(min(y[2:]) for z in out for y in z)//G
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)
    assert result>15*S//10**5

points=[
    321332187485, 292900306236, 275300084052, 262317588397, 251937107872, 243238994533,
    235723294205, 229086805997, 223131252992, 217719594805, 212753008656, 208157794586,
    203877466799, 199867741684, 196093233263, 192525200871, 189139970069, 185917798314,
    182842042659, 179898537617, 177075122376, 174361276189, 171747833454, 169226758404,
    166790964975, 164434171390, 162150781690, 159935788419, 157784692068, 155693433922,
    153658339715, 151676072050, 149743590010, 147858114673, 146017099533, 144218205001,
    142459276334, 140738324444, 139053509153, 137403124521, 135785585955, 134199418826,
    132643248417, 131115790980, 129615845796, 128142288081, 126694062632, 125270178143,
    123869702079, 122491756069, 121135511735, 119800186925, 118485042292, 117189378188,
    115912531837, 114653874753, 113412810389, 112188771978, 110981220559, 109789643163,
    108613551147, 107452478660, 106305981229, 105173634452, 104055032791, 102949788460,
    101857530383, 100777903240, 99710566574, 98655193960, 97611472239, 96579100792,
    95557790875, 94547264994, 93547256314, 92557508119, 91577773295, 90607813854,
    89647400480, 88696312110, 87754335535, 86821265028, 85896901993, 84981054633,
    84073537641, 83174171906, 82282784232, 81399207083, 80523278330, 79654841018,
    78793743151, 77939837472, 77092981275, 76253036210, 75419868107, 74593346808,
    73773346005, 72959743087, 72152418995, 71351258086, 70556147998, 69766979530,
    68983646517, 68206045723, 67434076726, 66667641820, 65906645916, 65150996445,
    64400603270, 63655378603, 62915236917, 62180094873, 61449871241, 60724486834,
    60003864430, 59287928715, 58576606215, 57869825239, 57167515816, 56469609643,
    55776040033, 55086741858, 54401651507, 53720706832, 53043847108, 52371012985,
    51702146450, 51037190783, 50376090520, 49718791417, 49065240409, 48415385583,
    47769176137, 47126562351, 46487495559, 45851928113, 45219813359, 44591105608,
    43965760106, 43343733013, 42724981377, 42109463105, 41497136945, 40887962463,
    40281900019, 39678910745, 39078956530, 38481999993, 37888004472, 37296933998,
    36708753282, 36123427697, 35540923258, 34961206612, 34384245017, 33810006327,
    33238458982, 32669571988, 32103314909, 31539657846, 30978571433, 30420026816,
    29863995648, 29310450071, 28759362708, 28210706654, 27664455457, 27120583118,
    26579064071, 26039873181, 25502985730, 24968377406, 24436024301, 23905902893,
    23377990046, 22852262994, 22328699340, 21807277041, 21287974406, 20770770086,
    20255643068, 19742572664, 19231538510, 18722520555, 18215499056, 17710454571,
    17207367953, 16706220346, 16206993174, 15709668142, 15214227224, 14720652662,
    14228926959, 13739032873, 13250953413, 12764671834, 12280171634, 11797436545,
    11316450531, 10837197785, 10359662722, 9883829975, 9409684393, 8937211035,
    8466395167, 7997222256, 7529677970, 7063748173, 6599418917, 6136676446,
    5675507186, 5215897747, 4757834915, 4301305652, 3846297091, 3392796534,
    2940791449, 2490269467, 2041218378, 1593626130, 1147480825, 702770717,
    259484210, -182390149, -622863664, -1061947501, -1499652685, -1935990106,
    -2370970517, -2804604541, -3236902669, -3667875265, -4097532567, -4525884691,
    -4952941627, -5378713250, -5803209314, -6226439458, -6648413208, -7069139976,
    -7488629065, -7906889668, -8323930873, -8739761661, -9154390910, -9567827395,
    -9980079794, -10391156681, -10801066536, -11209817744, -11617418593, -12023877279,
    -12429201907, -12833400492, -13236480959, -13638451147, -14039318808, -14439091610,
    -14837777135, -15235382887, -15631916284, -16027384667, -16421795297, -16815155360,
    -17207471961, -17598752132, -17989002832, -18378230945, -18766443282, -19153646585,
    -19539847524, -19925052701, -20309268650, -20692501835, -21074758657, -21456045451,
    -21836368485, -22215733966, -22594148038, -22971616782, -23348146219, -23723742308,
    -24098410951, -24472157991, -24844989212, -25216910340, -25587927049, -25958044953,
    -26327269613, -26695606537, -27063061178, -27429638937, -27795345163, -28160185154,
    -28524164158, -28887287370, -29249559940, -29610986966, -29971573500, -30331324546,
    -30690245061, -31048339954, -31405614093, -31762072296, -32117719338, -32472559953,
    -32826598827, -33179840607, -33532289894, -33883951251, -34234829198, -34584928213,
    -34934252735, -35282807164, -35630595859, -35977623141, -36323893293, -36669410559,
    -37014179147, -37358203227, -37701486933, -38044034361, -38385849575, -38726936601,
    -39067299431, -39406942021, -39745868295, -40084082143, -40421587422, -40758387954,
    -41094487532, -41429889913, -41764598825, -42098617964, -42431950995, -42764601552,
    -43096573238, -43427869629, -43758494267, -44088450667, -44417742317, -44746372673,
    -45074345164, -45401663191, -45728330127, -46054349319, -46379724085, -46704457717,
    -47028553481, -47352014615, -47674844334, -47997045825, -48318622251, -48639576748,
    -48959912429, -49279632382, -49598739671, -49917237335, -50235128390, -50552415829,
    -50869102619, -51185191709, -51500686019, -51815588452, -52129901886, -52443629176,
    -52756773157, -53069336643, -53381322424, -53692733270, -54003571932, -54313841137,
    -54623543594, -54932681989, -55241258992, -55549277249, -55856739389, -56163648020,
    -56470005731, -56775815092, -57081078655, -57385798951, -57689978495, -57993619782,
    -58296725290, -58599297477, -58901338785, -59202851639, -59503838444, -59804301590,
    -60104243449, -60403666375, -60702572707, -61000964766, -61298844857, -61596215270,
    -61893078276, -62189436133, -62485291081, -62780645345, -63075501135, -63369860644,
    -63663726052, -63957099523, -64249983204, -64542379231, -64834289722, -65125716782,
    -65416662501, -65707128955, -65997118206, -66286632303, -66575673278, -66864243152,
    -67152343932, -67439977611, -67727146167, -68013851569, -68300095768, -68585880706,
    -68871208309, -69156080492, -69440499156, -69724466192, -70007983476, -70291052873,
    -70573676235, -70855855401, -71137592201, -71418888451, -71699745954, -71980166504,
    -72260151883, -72539703859, -72818824191, -73097514627, -73375776902, -73653612740,
    -73931023856, -74208011953, -74484578723, -74760725846, -75036454995, -75311767828,
    -75586665996, -75861151139, -76135224885, -76408888854, -76682144655, -76954993886,
    -77227438136, -77499478985, -77771118002, -78042356748, -78313196771, -78583639614,
    -78853686807, -79123339871, -79392600321, -79661469659, -79929949379,

]
weights=(41,216,27,272,27,216,41)
def quadrature():
    # Rule on seven equidistant nodes is exact through degree seven.
    for j in range(8):
        assert sum(w*F(k,6)**j for k,w in enumerate(weights))==F(840,j+1)

    assert len(points)==461 and 4*(1-r)/s==F(5000,20200) and r/s==F(162591,20200)
    assert rate(F('-.08'))<xi**461
    assert F(cdf((5000*S-162591*S*8//100)//20200),S)>xi**462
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

    panel(-8*10**12,-8*10**10,-1)
    panel(10**12,8*10**12+2,1)
    a=-8*10**10
    for j in range(461,0,-1):
        y=points[j-1]
        l=y-6-(y-6-a)%3
        h=l+15+((10**12-l)%3 if j==1 else 0)
        assert rate(F(l,10**12))<xi**j
        assert F(cdf(((5000*10**12+162591*h)*S//(20200*10**12))),S)>xi**j
        panel(a,l,0)
        a=h
    panel(a,10**12,0)
    return nodes

def verify_errors():
    assert 8<r/s<F('8.1') and F('5.01')*F('.28')<F('1.5')
    assert F('8.1')*F('.4')*upper(F('.486')**2/2)<F('3.7')
    assert 1+2/(1-xi**3)*F('.06')*F('3.7')<66
    assert F('8.57')*upper(F('5.01')*F('.14'))<18
    assert 66*upper(F('.512')+18*F('.046'))<260
    assert upper(F('.56'))<2
    assert 2*upper(-32+F('8.08'))/F('6.99')<F('2e-11')
    assert rate(F('-.99'))<F('1e-14')
    assert (4*(1-r)+r)/s>F('8.29')
    assert upper(-F('8.29')**2/2)<F('2e-15')
    # Bound the exponential moment of the weighted count at 1/8.
    for i in range(-99,-8):
        B=sum(F(raw,S)*upper(-F(L,T)*F(i,100))*(upper(F(d,8))-1)
              for (L,raw,m),(_,_,d) in zip(lists,M))
        n=int(8*(B+30))
        assert F(n+1,8)>B+30 and rate(F(i+1,100))<xi**n,i
    assert upper(-30)<F('1e-13')
    quad=2*(260*F('1.08')*F('.05')**8+2*F('14.93')*F('.06')**8)/F('.94')
    proxy=4*(F('1e-13')/4+F('2e-15')*upper(F('3.5'))/60)/F('.000044')
    holes=2*461*17*F('1e-12')
    assert quad+proxy+holes+F('2e-11')<F('8e-8')

xi_lo,xi_hi=[S],[S]
for _ in range(462):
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
        q=cdf((5000*S+162591*x)//20200)
        assert q>xi_hi[462]
        top=461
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

a=F(80,1000)
bb=F(105,1000)
n1=69
n0=32
def check_early():
    assert all(381*T//100<=L<=392*T//100 and d==3 for L,m,d in M[:n0])
    assert sum(w for L,w,m in lists[:n0])<355*S//1000
    assert upper(F('.26')**2/2)<F('1.035')
    assert s*s-a*a<F('.094')**2
    assert tailupper(F(-3,2))<F('.07')
    assert F('.93')*F('.99')>F('.92')
    events=[(2,2,0),(3,6,-35),(7,60,-145),(61,300,-270),(301,1200,-550),(1201,None,-1150)]
    worst=100
    for j,k,t0 in events:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+F('.094')*F(3,2))/a)
        assert q<(xi**(3*k) if k else xi**18200/100)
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
    assert linear-quad>F('6.00505e-17')

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('6.00505e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('5.91218e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    low=Box('0.23826376374314652441800125184414661')
    print("Gap to the lower estimate",(q-low).fmt(43))
    assert q-low<Box('3.592150e-17')
    assert q<Box('.238263763743146560339495')
    assert previous-q>Box('7.1379e-21')


G=8000
K=7
J0,J1=-3*G//10,7*G//10
H=9*G//20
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
        q=cdf((5000*S+162591*x)//20200)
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
    from math import factorial
    assert K==7 and J0*10==-3*G and J1*10==7*G
    # For m raw hits through the current group before adding one more,
    # thresholds through m=7,11,19 have the following lower quantile bounds.
    bounds=[(8,F('1.45')),(12,F('1.24')),(20,F('.95'))]
    assert all(tailupper(z)<xi**(d*t) for t,z in bounds)
    assert F('.093')**2<s*s-a*a<F('.094')**2
    assert max(tailupper((4*(1-r)-r)/s),tailupper(-(4*(1-r)+r)/s))<F('1e-14')
    large=F(4,10**14)
    for j in range(-1000,1000):
        x,y=F(j,1000),F(j+1,1000)
        V=F('.355' if d==3 else '.904')*upper(max(-F('3.78')*x,-F('3.95')*x))
        u=min(rate(y),tailupper(-(4*(1-r)+r*x)/s))
        def prob(k):
            return min(1,V**k/factorial(k))
        def bound(n):
            t,z=bounds[n]
            val=4*(1-r)+r*y-a*z
            return min(u,(1-xi**(d*t))*tailupper(val/(F('.093') if val>=0 else F('.094'))))
        left=bound(0) if j<-300 or j>=700 else 0
        large+=(left+prob(8)*bound(1)+prob(12)*bound(2)+prob(20)*u)/1000
    term=2*F('1.035')*large/(1-xi**d)
    print('Omitted cost in units of 10^-8 for weight',d,'is at most',int(term*10**8)+1)
    return int(term*10**8)+1


def small_middle():
    assert all(378*T//100<=L<=395*T//100 for L,w,m in lists[:n1])
    assert all(d==4 for _,_,d in M[n0:n1])
    assert sum(w for L,w,m in lists[:n1])<904*S//1000
    assert F('.064')**2 < s*s-bb*bb < F('.065')**2
    assert tailupper(F('2.08'))<xi**8
    # A lower bound for sign on an ordinary size two middle first hit.
    def sign(x):
        t=bb*F('2.08')-4*(1-r)-r*x
        return 2*cdf(t*S//(F('.065') if t>=0 else F('.064')))-S
    assert sign(F('-.8'))>0
    assert F('.95')*F('3.78')>F('.904')*F('3.95')
    G=1000
    sm=0
    for j in range(-800,2000):
        x,y=F(j,G),F(j+1,G)
        B,L=(F('.904'),F('3.95')) if j<0 else (F('.95'),F('3.78'))
        h=sign(y)
        if h>0:
            term=lower(-F('3.56')*y-max(x*x,y*y)/2+B*(1-upper(-L*x)))
        else:
            term=upper(-F('3.56')*x-min(x*x,y*y)/2+B*(1-lower(-L*y)))
        sm+=h*term
    tail=upper(-F('3.56')*2-2+F('.95'))/F('3.56')
    print("Small middle balance lower in millionths",int((sm/(G*S)-tail)*10**6))
    assert sm/(G*S)-tail>F('.16')
    events=[(3,4,40),(5,15,-10),(16,60,-130),(61,300,-305),(301,1200,-610),(1201,None,-1250)]
    worst=100
    for j,k,t0 in events:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+F('.065')*F(3,2))/bb)
        assert q<(xi**(4*k) if k else xi**18200/100)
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
    H=3*G//5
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
    small_middle()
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
    assert min(a0,b0,c0)>250
