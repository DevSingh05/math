"""Five nested selector segments. Run with assertions enabled."""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
T = 10**7
M = [
    (38205769, 78858484024109138, 2),
    (38304144, 82658191749835139, 2),
    (38378964, 86441084926209993, 2),
    (38444640, 90206024031558782, 2),
    (38505084, 93951966412355181, 2),
    (38562107, 97677950432069805, 2),
    (38616723, 101383091948692231, 2),
    (38669564, 105066579031013488, 2),
    (38721056, 108727668436148351, 2),
    (38771497, 112365689132013130, 2),
    (38821109, 115980026446174210, 2),
    (38870054, 119570132633282405, 2),
    (38918463, 123135516307638789, 2),
    (38966434, 126675744204433322, 2),
    (38266886, 86445645174832478, 2),
    (38293570, 88762211161181830, 2),
    (38320482, 91061428329440253, 2),
    (38347611, 93343150498127363, 2),
    (38374951, 95607265399866261, 2),
    (38402492, 97853690003576064, 2),
    (38430227, 100082375192279403, 2),
    (38458149, 102293302254746792, 2),
    (38486251, 104486478207689238, 2),
    (38514527, 106661941643017569, 2),
    (38542971, 108819758050035012, 2),
    (38571577, 110960018645985339, 2),
    (38600338, 113082840376052831, 2),
    (38629251, 115188365913362338, 2),
    (38658311, 117276762489527419, 2),
    (38687511, 119348217216842909, 2),
    (38716849, 121402944104996079, 2),
    (38746320, 123441173536000045, 2),
    (38300973, 89111204978952714, 3),
    (38327964, 90535993563882280, 3),
    (38355074, 91949646958223845, 3),
    (38382299, 93352384443665797, 3),
    (38409638, 94744439422308451, 3),
    (38437088, 96126056094213821, 3),
    (38464646, 97497490288018467, 3),
    (38492309, 98859006969095936, 3),
    (38520075, 100210884392619029, 3),
    (38547943, 101553408289272683, 3),
    (38575910, 102886873526478881, 3),
    (38603975, 104211585769621475, 3),
    (38632136, 105527858159596527, 3),
    (38660391, 106836010482199558, 3),
    (38688739, 108136371659963324, 3),
    (38717178, 109429278921545041, 3),
    (38745707, 110715073648664219, 3),
    (38774325, 111994106359777315, 3),
    (38332549, 108593840328260478, 4),
    (38364531, 109808166923169052, 4),
    (38396568, 111017050499944108, 4),
    (38428660, 112220848617494603, 4),
    (38460810, 113419922020109405, 4),
    (38493018, 114614640211872456, 4),
    (38525286, 115805373493212727, 4),
    (38557616, 116992499331664273, 4),
    (38590008, 118176397583796224, 4),
    (38622465, 119357452884247650, 4),
    (38654987, 120536053849382680, 4),
    (38687576, 121712593077290601, 4),
    (38720233, 122887467147785698, 4),
    (38752961, 124061076622407145, 4),
    (38785759, 125233824451729428, 4),
    (38818630, 126406118364396806, 4),
    (38851576, 127578369274433695, 4),
    (38884597, 128750992077589568, 4),
    (38917696, 129924405651338972, 4),
    (38409962, 172052631427846245, 5),
    (38457340, 173596342230344463, 5),
    (38504697, 175142766145264317, 5),
    (38552046, 176692471713883668, 5),
    (38599395, 178246029567705688, 5),
    (38646755, 179804021834472530, 5),
    (38694133, 181367029596813945, 5),
    (38741539, 182935644388485840, 5),
    (38788982, 184510460878582198, 5),
    (38836469, 186092077916647598, 5),
    (38884007, 187681104803352941, 5),
    (38931606, 189278155019819775, 5),
    (38979271, 190883846227620245, 5),
    (39027010, 192498807584565413, 5),
    (39074830, 194123670338691798, 5),
    (39122738, 195759078279387636, 5),
    (39170741, 197405678331379015, 5),
    (39218846, 199064127870518462, 5),
    (39267058, 200735092633559659, 5),
    (39315384, 202419246718157358, 5),
    (39363831, 204117273627980409, 5),
    (39412405, 205829865227598358, 5),
    (39461112, 207557725922932846, 5),
    (39509959, 209301567435693812, 5),
    (39558952, 211062116119168111, 5),
    (39608097, 212840106687544070, 5),
    (39657401, 214636287441474047, 5),
    (39706869, 216451417132737093, 5),
    (39756507, 218286272280027087, 5),
    (39806323, 220141636717826234, 5),
    (39856323, 222018314137757219, 5),
    (39906513, 223917119727681674, 5),
    (39956898, 225838885397263519, 5),
    (40007487, 227784458732856383, 5),
    (40155284, 66075767322480365, 6),
    (40172642, 66649746073863721, 6),
    (40190124, 67231333671919008, 6),
    (40207731, 67820794915931935, 6),
    (40225465, 68418400616522738, 6),
    (40243327, 69024427595646182, 6),
    (40261320, 69639158686591562, 6),
    (40279444, 70262883034549417, 6),
    (40297703, 70895897599445138, 6),
    (40316098, 71538505653105404, 6),
    (40334631, 72191018582658491, 6),
    (40353304, 72853755289400796, 6),
    (40372119, 73527042489363668, 6),
    (40391080, 74211216216146844, 6),
    (40410187, 74906620618651801, 6),
    (40429444, 75613609463915160, 6),
    (40448853, 76332546137108836, 6),
    (40468417, 77063803942106629, 6),
    (40488138, 77807767003184610, 6),
    (40508020, 78564829964454141, 6),
    (40528064, 79335399492695630, 6),
    (40548275, 80119893375658480, 6),
    (40568654, 80918742626027901, 6),
    (40589206, 81732391180858379, 6),
    (40609932, 82561295901573651, 6),
    (40630838, 83405928377367021, 6),
    (40651926, 84266774925201338, 6),
    (40673199, 85144337491509241, 6),
    (40694662, 86039133351626429, 6),
    (40716318, 86951697814892056, 6),
    (40738170, 87882582721815375, 6),
    (40760224, 88832359149176015, 6),
    (40782483, 89801616808890581, 6),
    (40804951, 90790965550846475, 6),
    (40925083, 78776977614701304, 7),
    (40947731, 79662089963866682, 7),
    (40970598, 80566125461200413, 7),
    (40993689, 81489684554982183, 7),
    (41017008, 82433389617075817, 7),
    (41040562, 83397885974627193, 7),
    (41064354, 84383841910064519, 7),
    (41088392, 85391950982418721, 7),
    (41112679, 86422932801097163, 7),
    (41137222, 87477534057581638, 7),
    (41162027, 88556529815051119, 7),
    (41187100, 89660725313853123, 7),
    (41212447, 90790957519051066, 7),
    (41238075, 91948095636273193, 7),
    (41263990, 93133043690957834, 7),
    (41290200, 94346742333824861, 7),
    (41316712, 95590170130498489, 7),
    (41343532, 96864345624903377, 7),
    (41370670, 98170329660585153, 7),
    (41398132, 99509227444106752, 7),
    (41425927, 100882190608444475, 7),
    (41454064, 102290419534308652, 7),
    (41482550, 103735166961086948, 7),
    (41511397, 105217739534391387, 7),
    (41540612, 106739500901152776, 7),
    (41570206, 108301875320563674, 7),
    (41600189, 109906351275021950, 7),
    (41630571, 111554483533526654, 7),
    (41661363, 113247898052244145, 7),
    (41692577, 114988295843375668, 7),
    (41724224, 116777456844025203, 7),
    (41756316, 118617244300916376, 7),
    (41788866, 120509610444731716, 7),
    (41907675, 107272543310619500, 8),
    (41940914, 109027844565307036, 8),
    (41974647, 110834845433356342, 8),
    (42008887, 112695613519717535, 8),
    (42043651, 114612319459376531, 8),
    (42078953, 116587243469703756, 8),
    (42114811, 118622782128745945, 8),
    (42151240, 120721454927575018, 8),
    (42188260, 122885913308010468, 8),
    (42225888, 125118946989024867, 8),
    (42264144, 127423495263897356, 8),
    (42303047, 129802654682277238, 8),
    (42342620, 132259689895451245, 8),
    (42382884, 134798045631325550, 8),
    (42423861, 137421357313749725, 8),
    (42465576, 140133465296929606, 8),
    (42508053, 142938427744181753, 8),
    (42551319, 145840536443947491, 8),
    (42595401, 148844332625807492, 8),
    (42640329, 151954625035926623, 8),
    (42686130, 155176508464384601, 8),
    (42732839, 158515385209767126, 8),
    (42780486, 161976986995642642, 8),
    (42829107, 165567399372412993, 8),
    (42878738, 169293088830480489, 8),
    (43006801, 154097475540898054, 9),
    (43058260, 157672517467685155, 9),
    (43110840, 161387508284633026, 9),
    (43164586, 165249838274357749, 9),
    (43219544, 169267390941166482, 9),
    (43275763, 173448582621605210, 9),
    (43333296, 177802406116381361, 9),
    (43392196, 182338478544731160, 9),
    (43452523, 187067094627643412, 9),
    (43514336, 191999283791390049, 9),
    (43577700, 197146874710600866, 9),
    (43642685, 202522564676989241, 9),
    (43709363, 208139998418309471, 9),
    (43777812, 214013853552583818, 9),
    (43848112, 220159934487217781, 9),
    (43920353, 226595279789722985, 9),
    (43994625, 233338277199053023, 9),
    (44071029, 240408795526716249, 9),
    (44149671, 247828328018808325, 9),
    (44281579, 115721542177320808, 10),
    (44323353, 119428943737037022, 10),
    (44366451, 123328729168773655, 10),
    (44410943, 127434396300481961, 10),
    (44456901, 131760643861372368, 10),
    (44504405, 136323501466527864, 10),
    (44553540, 141140476623311313, 10),
    (44604397, 146230720762131425, 10),
    (44657076, 151615217295413951, 10),
    (44711681, 157316995254776734, 10),
    (44768328, 163361372784614991, 10),
    (44827141, 169776234679275957, 10),
    (44888253, 176592349698436796, 10),
    (44951811, 183843735124790705, 10),
    (45017972, 191568075208910644, 10),
    (45086909, 199807204697445145, 10),
    (45158809, 208607666820287416, 10),
    (45233878, 218021361848255784, 10),
    (45312341, 228106300967437825, 10),
    (45394444, 238927487043277084, 10),
    (45480458, 250557945941065714, 10),
    (45570683, 263079939806691665, 10),
    (45665450, 276586398353790538, 10),
    (45765126, 291182615217560397, 10),
    (45870116, 306988265902159127, 10),
    (45980876, 324139819413992937, 10),
    (46097914, 342793432148840991, 10),
    (46221798, 363128439271277029, 10),
    (46349444, 364102557250380638, 10),
    (46477293, 364102557250380638, 10),
    (46605188, 364102557250380638, 10),
    (46733140, 364102557250380638, 10),
    (46861163, 364102557250380638, 10),
    (46989269, 364102557250380638, 10),
    (47101275, 272064732490167539, 10),
]
lists = [(L,435**10*m*S//10**45,(435**10-434**d*435**(10-d))*m*S//10**45)
         for L,m,d in M]
assert len(lists)==len(M)==249
assert all(381*T//100<=L<=493*T//100 and 2<=d<=10 for L,m,d in M)
assert all(1000*L>=442*d*T for L,m,d in M)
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
s,r=F(440,3041),F(3009,3041)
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
groups=[
    (800, -189),(1300, -283),(2100, -396),(3200, -514),
    (4700, -644),(6700, -784),(9000, -921),(11000, -1024),
    (12500, -1095),(13400, -1136),(14100, -1166),(14600, -1188),
    (14900, -1200),(15200, -1213),(15400, -1221),(15600, -1229),
    (15700, -1233),(15800, -1237),(15820, -1238),(15840, -1239),
    (15855, -1239),(15860, -1240),(None, -1240),
]
def check_large():
    assert cap(F('-1.19'))<1290
    assert upper(F('.17'))<F('1.186') and F('.186')*1290-F('.17')*1540 < -21
    assert tailupper(F('-5.19'))+upper(-21)<F(11,10**8)
    assert xi**15401*11/10**8<F(1,2**74)
    assert xi**460<F(7,20) and F('.3')*F('4.6')>1
    n=0
    assert groups[-1][0] is None
    gaps=[]
    for end,u in groups:
        assert end is None or n<end<=15860
        t=F(u,1000)
        val=xi**(end or 15860)
        assert rate(t)<val,(n,float(rate(t)/val))
        A=max(F('3.81')*61,F('.442')*(n+1))-4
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
        assert gap>F('4.6'),(n,float(gap))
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
    371863247649, 338398988252, 317683566875, 302403199093, 290185397185, 279947737620,
    271101775472, 263290643984, 256280971677, 249911462331, 244065801759, 238657245278,
    233619309232, 228899871915, 224457284111, 220257718121, 216273309187, 212480820378,
    208860662986, 205396164265, 202073010964, 198878820189, 195802804050, 192835504465,
    189968581153, 187194640478, 184507096008, 181900053979, 179368218479, 176906812410,
    174511511168, 172178386647, 169903859692, 167684659521, 165517788899, 163400494137,
    161330239106, 159304682656, 157321658900, 155379159952, 153475320748, 151608405655,
    149776796631, 147978982711, 146213550650, 144479176579, 142774618528, 141098709731,
    139450352598, 137828513286, 136232216798, 134660542541, 133112620307, 131587626611,
    130084781367, 128603344850, 127142614923, 125701924505, 124280639238, 122878155360,
    121493897739, 120127318070, 118777893208, 117445123633, 116128532029, 114827661971,
    113542076705, 112271358020, 111015105198, 109772934038, 108544475952, 107329377113,
    106127297670, 104937911012, 103760903076, 102595971707, 101442826054, 100301186004,
    99170781653, 98051352810, 96942648529, 95844426670, 94756453485, 93678503231,
    92610357801, 91551806381, 90502645122, 89462676832, 88431710687, 87409561952,
    86396051725, 85391006689, 84394258876, 83405645449, 82425008492, 81452194808,
    80487055733, 79529446953, 78579228338, 77636263775, 76700421015, 75771571527,
    74849590358, 73934355996, 73025750246, 72123658110, 71227967666, 70338569962,
    69455358907, 68578231172, 67707086096, 66841825586, 65982354037, 65128578243,
    64280407317, 63437752613, 62600527653, 61768648056, 60942031466, 60120597493,
    59304267643, 58492965263, 57686615482, 56885145152, 56088482800, 55296558572,
    54509304185, 53726652881, 52948539379, 52174899834, 51405671788, 50640794140,
    49880207095, 49123852135, 48371671977, 47623610543, 46879612919, 46139625329,
    45403595099, 44671470630, 43943201364, 43218737762, 42498031268, 41781034292,
    41067700177, 40357983177, 39651838433, 38949221951, 38250090577, 37554401977,
    36862114616, 36173187736, 35487581341, 34805256170, 34126173688, 33450296060,
    32777586138, 32108007444, 31441524152, 30778101075, 30117703645, 29460297905,
    28805850488, 28154328606, 27505700037, 26859933112, 26216996700, 25576860196,
    24939493513, 24304867065, 23672951759, 23043718981, 22417140590, 21793188902,
    21171836684, 20553057144, 19936823916, 19323111059, 18711893042, 18103144738,
    17496841411, 16892958716, 16291472682, 15692359710, 15095596561, 14501160354,
    13909028552, 13319178961, 12731589719, 12146239290, 11563106460, 10982170326,
    10403410294, 9826806071, 9252337660, 8679985351, 8109729720, 7541551621,
    6975432180, 6411352791, 5849295110, 5289241052, 4731172783, 4175072718,
    3620923515, 3068708069, 2518409511, 1970011201, 1423496726, 878849892,
    336054726, -204904536, -744043445, -1281377347, -1816921386, -2350690507,
    -2882699461, -3412962807, -3941494915, -4468309970, -4993421976, -5516844759,
    -6038591968, -6558677080, -7077113403, -7593914078, -8109092082, -8622660231,
    -9134631183, -9645017440, -10153831351, -10661085114, -11166790779, -11670960251,
    -12173605292, -12674737521, -13174368420, -13672509335, -14169171476, -14664365923,
    -15158103624, -15650395400, -16141251948, -16630683837, -17118701517, -17605315318,
    -18090535450, -18574372009, -19056834974, -19537934214, -20017679483, -20496080430,
    -20973146593, -21448887406, -21923312197, -22396430191, -22868250514, -23338782190,
    -23808034145, -24276015207, -24742734111, -25208199496, -25672419909, -26135403806,
    -26597159550, -27057695420, -27517019604, -27975140205, -28432065241, -28887802646,
    -29342360270, -29795745886, -30247967180, -30699031766, -31148947174, -31597720860,
    -32045360204, -32491872511, -32937265010, -33381544861, -33824719150, -34266794890,
    -34707779029, -35147678443, -35586499939, -36024250260, -36460936080, -36896564009,
    -37331140592, -37764672311, -38197165586, -38628626772, -39059062167, -39488478004,
    -39916880461, -40344275654, -40770669643, -41196068428, -41620477957, -42043904118,
    -42466352745, -42887829618, -43308340464, -43727890956, -44146486714, -44564133308,
    -44980836256, -45396601025, -45811433033, -46225337649, -46638320191, -47050385934,
    -47461540100, -47871787868, -48281134369, -48689584688, -49097143867, -49503816902,
    -49909608744, -50314524302, -50718568440, -51121745983, -51524061710, -51925520362,
    -52326126636, -52725885190, -53124800642, -53522877570, -53920120514, -54316533972,
    -54712122408, -55106890246, -55500841873, -55893981638, -56286313855, -56677842802,
    -57068572720, -57458507815, -57847652261, -58236010192, -58623585713, -59010382892,
    -59396405766, -59781658338, -60166144577, -60549868422, -60932833780, -61315044524,
    -61696504499, -62077217517, -62457187360, -62836417780, -63214912499, -63592675210,
    -63969709577, -64346019233, -64721607784, -65096478808, -65470635855, -65844082447,
    -66216822078, -66588858215, -66960194299, -67330833744, -67700779939, -68070036244,
    -68438605996, -68806492506, -69173699058, -69540228915, -69906085311, -70271271458,
    -70635790543, -70999645730, -71362840159, -71725376945, -72087259182, -72448489941,
    -72809072268, -73169009189, -73528303706, -73886958800, -74244977430, -74602362532,
    -74959117023, -75315243798, -75670745729, -76025625671, -76379886454, -76733530892,
    -77086561775, -77438981876, -77790793947, -78142000720, -78492604909, -78842609206,
    -79192016288, -79540828809, -79889049408, -80236680704, -80583725296, -80930185767,
    -81276064683, -81621364588, -81966088014, -82310237470, -82653815452, -82996824437,
    -83339266885, -83681145240, -84022461927, -84363219359, -84703419927, -85043066011,
    -85382159972, -85720704156, -86058700892, -86396152496, -86733061266, -87069429486,
    -87405259424, -87740553334, -88075313453, -88409542007, -88743241204, -89076413239,
    -89409060291, -89741184526,
]
weights=(41,216,27,272,27,216,41)
def quadrature():
    # Rule on seven equidistant nodes is exact through degree seven.
    for j in range(8):
        assert sum(w*F(k,6)**j for k,w in enumerate(weights))==F(840,j+1)

    assert len(points)==428 and 4*(1-r)/s==F(128,440) and r/s==F(3009,440)
    assert rate(F('-.09'))<xi**428
    assert F(cdf((128*S-3009*S*9//100)//440),S)>xi**429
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
    for j in range(428,0,-1):
        y=points[j-1]
        l=y-6-(y-6-a)%3
        h=l+15+((10**12-l)%3 if j==1 else 0)
        assert rate(F(l,10**12))<xi**j
        assert F(cdf(((128*10**12+3009*h)*S//(440*10**12))),S)>xi**j
        panel(a,l,0)
        a=h
    panel(a,10**12,0)
    return nodes

def verify_errors():
    assert F('6.8')<r/s<F('8.1') and F('4.93')*F('.28')<F('1.5')
    assert F('8.1')*F('.4')*upper(F('.486')**2/2)<F('3.7')
    assert 1+2/(1-xi**2)*F('.06')*F('3.7')<98
    assert F('8.57')*upper(F('4.93')*F('.15'))<19
    assert 98*upper(F('.512')+19*F('.046'))<400
    assert upper(F('.56'))<2
    assert 2*upper(-32+F('8.08'))/F('6.99')<F('2e-11')
    assert rate(F('-.99'))<F('5e-11')
    assert (4*(1-r)+r)/s>F('7.1')
    assert tailupper(-F('7.1'))<F('7e-13')
    # Bound the exponential moment of the weighted count at 1/8.
    for i in range(-99,-9):
        B=sum(F(raw,S)*upper(-F(L,T)*F(i,100))*(upper(F(d,8))-1)
              for (L,raw,m),(_,_,d) in zip(lists,M))
        n=int(8*(B+30))
        assert F(n+1,8)>B+30 and rate(F(i+1,100))<xi**n,i
    assert upper(-30)<F('1e-13')
    quad=2*(400*F('1.09')*F('.05')**8+2*F('14.93')*F('.06')**8)/F('.94')
    proxy=4*(F('5e-11')/4+F('7e-13')*upper(F('3.5'))/41)/F('.000044')
    holes=2*428*17*F('1e-12')
    assert quad+proxy+holes+F('2e-11')<F('2e-6')

xi_lo,xi_hi=[S],[S]
for _ in range(429):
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
        q=cdf((128*S+3009*x)//440)
        assert q>xi_hi[429]
        top=428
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

a,b,c=F('.078'),F('.098'),F('.114')
cuts=[0,14,32,50,69]
for start,stop,target in zip(cuts,cuts[1:],(35,46,44,55)):
    assert abs(sum(raw for L,raw,m in lists[start:stop])-target*S//100)<S//10**12
sizes=[a,b,c,F('.129'),s]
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
    assert linear-quad>F('6.1991973e-17')

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('6.1991973e-17')
    q=p-(p-Box(1)/2**76)/(32*(1-eta))
    previous=p-(p-Box(1)/2**78)/(32*(1-Box('6.1752309e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    low=Box('0.23826376374314652442362625184414661')
    print("Gap to the lower estimate in Theorem 152",(q-low).fmt(43))
    assert q-low<Box('3.590095e-17')
    assert q<Box('.238263763743146560324573')
    assert previous-q>Box('1.84173e-21')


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
    assert F('.055')<sg and sg*sg<=vv<=(sg+F(1,S))**2<F('.067')**2
    assert G==8000 and H==4400 and K==7 and R==10**13
    assert tailupper(F('1.4'))<xi**32 and c2*5<2*S
    assert r*F('.4')/a<6 and r*F('.4')*upper(-F('1.4')**2/2)/a<2
    assert 2*tailupper(-F('.55')/F('.067'))<F('1e-12')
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
        q=cdf((128*S+3009*x)//440)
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


# Cumulative mass bounds, displacement
# brackets before division by r, then cut positions in thousandths.
mass_bounds=list(map(F,['.36','.82','1.26','1.81']))
spread=[(F('.121'),F('.122')),(F('.106'),F('.107')),(F('.089'),F('.090')),(F('.065'),F('.066'))]
early_events=[(3,6,-80),(7,60,-180),(61,300,-320),(301,1200,-540),(1201,None,-1060)]
events=[early_events,[(3,6,-20)]+early_events[1:],
        [(3,4,40),(5,15,-40),(16,60,-145),(61,300,-340),(301,1200,-650),(1201,None,-1200)],
        [(4,4,90),(5,15,-15),(16,60,-145),(61,300,-350),(301,1200,-700),(1201,None,-1280)]]

def outer_error():
    # Two derivatives of the joint Poisson probabilities, summed in absolute value.
    assert F('1.81')*upper(F('3.91')*F('.4'))<F('8.7')
    assert 16*F('8.7')<12**2 and 3*16*F('8.7')<418
    # Derivatives of the baseline clip vanish below .15. On [.15,.70]
    # the first derivative sum for the Poisson probabilities is below 5.
    # This covers zero preceding hits, when the clip has no upper break.
    assert K==7 and max(degree)*(K+1)==32 and min(degree)==2
    assert rate(F('.15'))<xi**32 and all(2<=e<=4 for e in degree)
    assert tailupper(F('1.4'))<xi**32
    assert F('.4')*r/s*upper(-F('1.4')**2/2)<F('1.2') and F('.4')*(r/s)**2<21
    assert F('1.81')*upper(-F('3.82')*F('.15'))<F('1.03') and upper(F('1.03'))<F('2.81')
    assert 16*F('1.03')<5**2
    # Smoothed clip, normalized by the retention probability.
    assert min(lo for lo,hi in spread)>=F('.060')
    assert F('.06')*17>1 and F('.06')**4*400**2>2 and (1-xi**2)*218>1
    smooth=F('1.1')*(1+24+418+26*17+400)
    clip=218*(F('.55')*(12*F('1.2')+21)+2*F('1.2')*F('2.81'))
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
    assert max(tailupper((4*(1-r)-r)/s),tailupper(-(4*(1-r)+r)/s))<F('3e-11')
    large=F(1,10**10)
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
    left=mass_bounds[stage]
    assert sum(w for L,w,m in lists[:cuts[stage+1]])<left*S
    assert all(d==degree[stage] for L,m,d in M[cuts[stage]:cuts[stage+1]])
    assert upper(F('.26')**2/2)<F('1.035')
    assert tailupper(F(-3,2))<F('.07')
    assert F('.93')*F('.99')>F('.92') and F('.84')*F('1.22')>1
    assert all(382*T//100<=L<=391*T//100 for L,w,m in lists[:n1])
    assert all(d==3 for _,_,d in M[32:50]) and all(d==4 for _,_,d in M[50:n1])
    # Compare with the full prefix intensity through the end of this group.
    def signed_test(n,zs):
        h=xi**degree[stage]
        for j,z in enumerate(zs):
            assert tailupper(F(z,1000))<h**n+j*(h**(n-1)-h**n)/len(zs)
        def sign(x):
            sm=0
            for z in zs:
                t=u*F(z,1000)-4*(1-r)-r*x
                sm+=cdf(t*S//(sh if t>=0 else sl))
            return 2*sm//len(zs)-S
        assert sign(F('-.8'))>0
        def density_term(j):
            low=high=0
            for (a,b),(L,m,_) in zip(powers(j*(S//1000),cuts[stage+1]),lists):
                low+=m*(S-b)//S
                high+=up(m*(S-a),S)
            return F(low,S),F(high,S)
        A=F('3.82')*n-4
        past=density_term(-800)
        sm=0
        for j in range(-800,2000):
            x,y=F(j,1000),F(j+1,1000)
            future=density_term(j+1)
            h=sign(y)
            if h>0:
                term=lower(-A*y-max(x*x,y*y)/2+past[0])
            else:
                term=upper(-A*x-min(x*x,y*y)/2+future[1])
            sm+=h*term
            past=future
        tail=upper(-A*2-2+left)/A
        print("Balance lower in millionths, group and count", stage+1,n,int((sm/(1000*S)-tail)*10**6))
        assert sm/(1000*S)-tail>F('.005')
    signed_test(2,[2200] if stage<3 else [2091,2117,2145,2174,2205,2239,2275,2315])
    if stage==3:
        signed_test(3,[1900])
    worst=100
    assert events[stage][0][0]==(4 if stage==3 else 3) and events[stage][-1][1] is None
    assert all(k+1==j for (_,k,_),(j,_,_) in zip(events[stage],events[stage][1:]))
    for j,k,t0 in events[stage]:
        t=F(t0,1000)
        q=tailupper((4*(1-r)+r*t+sh*F(3,2))/u)
        assert q<(xi**(degree[stage]*k) if k else xi**15400/100)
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
    assert max(cost)<=1500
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
