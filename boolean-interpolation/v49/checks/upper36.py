"""Three retention probabilities. Run with Python 3, assertions enabled."""
from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
M = [
    6100207572, 12510381015, 13809926803, 19351056460, 19548925816, 24802565267,
    24328631440, 29405231220, 28436241262, 33388255912, 32028718573, 36890053058,
    35211196049, 40006610699, 38060427599, 42808928943, 40634846694, 12795454302,
    32376748395, 13973651851, 33978780173, 15055036100, 35451367479, 16048832686,
    36809418256, 16963265289, 38065527385, 17805659066, 39230444334, 18582534792,
    40313411813, 19299692028, 41322422800, 19962288999, 42264420900, 20574913589,
    43145462839, 21141648299, 43970850309, 21666130001, 44745238689, 22151601679,
    45472729478, 22600959493, 46156946495, 23016794575, 26716876490, 20990495808,
    27115398315, 21314773967, 27486745149, 21614738737, 27832708721, 21891950876,
    28154922813, 22147839693, 28454880212, 22383716515, 28733947743, 22600786276,
    28993378692, 22800158132, 29234325090, 22982854452, 29457847229, 23149819719,
    29664923089, 23301927272, 29856456155, 23439986567, 30033282692, 23564748816,
    30196178087, 23676912328, 30345862467, 23777127545, 30483005896, 23866000884,
    30608232923, 23944099168, 30722126679, 24011952423, 30825232407, 24070057765,
    30918060842, 24118881612, 31001091172, 24158862449, 31074773525, 24190413333,
    31139531683, 24213923255, 31195765067, 24229760019, 31243850362, 24238270955,
    31284144073, 24239785023, 31316983324, 24234613955, 31342687641, 24223053822,
    31361560188, 24205385749, 31373889093, 24181877153, 31379948241, 24152782849,
    31379998507, 24118345543, 31374288570, 24078796944, 31363055628, 24034358331,
    31346526211, 23985241196, 31324916916, 20800721656,
]
lists = [(L,135**3*m*S//10**18,
          (135**3-134**d*135**(3-d))*m*S//10**18)
         for L,m in zip([*range(369,386),*range(389,418),*range(420,492)],M)
         for d in (1 if L<386 else 2 if L<418 else 3,)]
assert len(lists)==len(M)==118
assert sum(raw for L,raw,m in lists)<8*S
assert min(m for L,raw,m in lists)>11*S//10**5
def up(a,b):
    return -((-a)//b)

def expbox(x):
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



xi=F(134,135)
s,r=F(32,257),F(255,257)
assert s*s+r*r==1
def lower(x):return F(expbox((S*x)//1)[0],S)
def upper(x):return F(expbox(-((-S*x)//1))[1],S)
def tailupper(x):
    if x>=-6:return F(cdf(-((-S*x)//1)),S)+F(1,10**14)
    return F(2,5)*upper(-x*x/2)/(-x)
def cap(t):
    return sum(F(raw,S)*upper(-F(L,100)*t) for L,raw,m in lists)
def rate(t):
    return tailupper(F(1,4)+F(255,32)*t)

groups=[
    (70, -135), (100, -189), (160, -273), (235, -355),
    (330, -438), (470, -539), (650, -647), (830, -740), (1050, -840),
    (1250, -921), (1450, -996), (1580, -1041), (1680, -1075), (1750, -1098),
    (1810, -1118), (1860, -1133), (1900, -1146), (None, -1161),
]
def check_large():
    assert 8*upper(F('4.91')*F('.9'))<700
    assert tailupper(F('-4.9'))+upper(-500)<F(1,10**6)
    assert xi**5701/10**6<F(1,2**81)
    assert xi**150<F(7,20)
    n=49
    gaps=[]
    for end,u in groups:
        t=F(u,1000)
        val=xi**(3*end) if end else xi**5850
        assert rate(t)<val,(n,float(rate(t)/val))
        A=F(369,100)*n-4
        z=cap(t)
        slope=A+t-F(491,100)*z
        assert slope>0,(n,float(slope))
        def interval(i):
            a,b=F(i,2000),F(i+1,2000)
            ex=(A+t)*a-b*b/2-z*(upper(F(491,100)*b)-1)
            return lower(min(ex,4))
        gap=slope*sum(interval(i) for i in range(300))/2000
        gaps.append(gap)
        assert gap>5,(n,float(gap))
        if end:n=end+1
    print('Least large-count ratio, lower in hundredths',int(min(gaps)*100))

def powers(x):
    # Bounds on exp(-Lx) for each successive length.
    assert x%100==0
    a,b=expbox(-369*x//100)
    l,h=expbox(-x//100)
    old=369
    for L,raw,m in lists:
        for _ in range(L-old):
            a,b=a*l//S,up(b*h,S)
        old=L
        yield a,b

def check_balances():
    G=1000
    out=[[0]*49 for _ in lists]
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
    base=xi**3
    rates=[base**j for j in range(49)]
    for i in range(-8*G//10,2*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        short=right[0][4]
        q=rate(F(i+1,G))
        scores=[0,0]+[2*int(S*max(0,min(1,(1-q/rates[j-1])/(1-base))))-S for j in range(2,49)]
        long=left[0][5]
        for idx in range(len(lists)):
            x,y=right[idx][0],left[idx][1]
            u,v=right[idx][2],left[idx][3]
            low=expbox(4*b-b*b//(2*S)-y)[0]*right[idx][4]//S
            high=up(expbox(4*a-a*a//(2*S)-x)[1]*left[idx][5],S)
            lo=0
            poly=[0]*49
            for j in range(48,1,-1):
                lo=scores[j]+min(u*lo,v*lo)//(S*j)
                poly[j]=lo
            for j in range(2,49):
                low,high=low*short//S,up(high*long,S)
                out[idx][j]+=min(poly[j]*low,poly[j]*high)//S
        left=right
    assert 8*upper(-F('3.69')*2)<1
    assert 2*upper(-F('3.38')*2-2)*10**4<F('3.38')
    result=min(min(y[2:]) for y in out)//G
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)
    assert result>3*S//10**4
def check_eta():
    xs=[F('-2.43687462731'),F('-2.17647327031'),F('-2.01298659863')]
    for d in (1,2,3):assert tailupper(xs[d-1])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    ls=[(F(L,100),F(raw,S),xs[int(L>=386)+int(L>=418)]) for L,raw,m in lists]
    linear=sum(raw*lower(expo(l))*F(cdf(((x-4*s)/r-l*s)*S//1),S) for l,raw,x in ls)
    quad=sum(raw*n*upper(expo(l+k))/2 for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-25',int((linear-quad)*10**25))
    assert linear-quad>F('5.727930e-17')

# Approximate breakpoints, each checked on both sides below.
points = [
    274431325779, 241753508430, 221237533944, 205948475148, 193622069156, 183220373731,
    174176948670, 166147136487, 158904892085, 152293572315, 146199947268, 140539385317,
    135246888493, 130271401300, 125572052143, 121115587617, 116874571075, 112826086773,
    108950787824, 105232183636, 101656097764, 98210249330, 94883925561, 91667722546,
    88553337782, 85533402519, 82601345044, 79751278270, 76977906600, 74276448220,
    71642569833, 69072331512, 66562139837, 64108707857, 61709020720, 59360306016,
    57060008098, 54805765727, 52595392554, 50426860014, 48298282275, 46207902948,
    44154083332, 42135291967, 40150095333, 38197149541, 36275192902, 34383039245,
    32519571917, 30683738368, 28874545255, 27091054014, 25332376836, 23597673016,
    21886145620, 20197038450, 18529633268, 16883247253, 15257230671, 13650964734,
    12063859634, 10495352729, 8944906871, 7412008861, 5896168022, 4396914877,
    2913799925, 1446392499, -5720284, -1442934513, -2865630395, -4274173105,
    -5668913590, -7050189306, -8418324915, -9773632937, -11116414358, -12446959202,
    -13765547064, -15072447619, -16367921090, -17652218694, -18925583062, -20188248632,
    -21440442020, -22682382375, -23914281705, -25136345192, -26348771488, -27551752992,
    -28745476121, -29930121551, -31105864464, -32272874768, -33431317310, -34581352085,
    -35723134420, -36856815163, -37982540858, -39100453904, -40210692721, -41313391895,
    -42408682321, -43496691343, -44577542879, -45651357550, -46718252797, -47778342991,
    -48831739545, -49878551018, -50918883208, -51952839253, -52980519719, -54002022685,
    -55017443828, -56026876502, -57030411815, -58028138699, -59020143984, -60006512464,
    -60987326959, -61962668381, -62932615790, -63897246454, -64856635903, -65810857980,
    -66759984895, -67704087272, -68643234196, -69577493261, -70506930609, -71431610975,
    -72351597729, -73266952912, -74177737274, -75084010312, -75985830306, -76883254347,
    -77776338377, -78665137216, -79549704594, -80430093179, -81306354607, -82178539508,
    -83046697535, -83910877387, -84771126833, -85627492740, -86480021093, -87328757018,
    -88173744806, -89015027929, -89852649065, -90686650117, -91517072231, -92343955814,
    -93167340553, -93987265433, -94803768753, -95616888141, -96426660575, -97233122390,
    -98036309302, -98836256415, -99632998241,
]
weights=(41,216,27,272,27,216,41)
def quadrature():
    # Rule on seven equidistant nodes is exact through degree seven.
    for j in range(8):
        assert sum(w*F(k,6)**j for k,w in enumerate(weights))==F(840,j+1)
    assert len(points)==165
    assert rate(F('-0.1'))<xi**165
    assert F(cdf(-F(35,64)*S//1),S)>xi**166
    # We use x coordinates in trillionths. Subdivide any longer piece.
    nodes={}
    def panel(a,b,kind):
        assert a<b
        h=(3999 if kind==0 else 39999)*10**6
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
    panel(-7*10**12,-10**11,-1)
    panel(10**12,7*10**12,1)
    a=-10**11
    for j in range(165,0,-1):
        y=points[j-1]
        l=y-6-(y-6-a)%3
        h=l+15+((10**12-l)%3 if j==1 else 0)
        assert rate(F(l,10**12))<xi**j
        assert F(cdf((S//4+255*h*S//(32*10**12))),S)>xi**j
        panel(a,l,0)
        a=h
    panel(a,10**12,0)
    return nodes

def verify_errors():
    # Cauchy estimates and proxy errors.
    assert 8*F('.4')*upper(F('.16')**2/2)<F('3.3')
    assert 1+2*135*F('.02')*F('3.3')<19
    assert 8*upper(F('.6'))<15
    assert 19*upper(F('.5002')+15*F('.005'))<35
    assert upper(F('.52'))<2
    assert 2*upper(F('-17.5'))/6<F('1e-6')
    assert 3*upper(8)<9000
    assert rate(-1)<F('1e-14') and tailupper(-F('8.21875'))<F('1e-14')
    assert upper(1)<3 and upper(-35)<F('1e-14')
    for i in range(-100,-10):
        W=cap(F(i,100))
        n=int(2*W)+28
        assert n+1>2*W+28 and rate(F(i+1,100))<xi**(3*n),i
    assert upper(F('1.25'))<F('3.5')
    ratio=F('.1')
    quad=2*(35*F('1.1')+2*F('12.9'))*ratio**8/(1-ratio)
    proxy=4*F('1e-14')*9000/F('.00011')
    holes=2*165*17*F('1e-12')
    assert quad+proxy+holes+F('1e-6')<F('7e-6')

xi_lo,xi_hi=[S],[S]
for _ in range(166):
    xi_lo.append(134*xi_lo[-1]//135)
    xi_hi.append(up(134*xi_hi[-1],135))

def values(kind,x):
    if kind==0:
        q=cdf(S//4+255*x//32)
        assert q>xi_hi[166]
        top=165
        while top and xi_hi[top]<=q:top-=1
        cut=[(max(0,xi_lo[k]-q),xi_hi[k]-q) for k in range(top+1)]
    u=v=0
    a=b=c=d=g=h=0
    for (lo,hi),(L,raw,m) in zip(powers(x),lists):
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
        if L<386:
            a+=raw*lo//S
            b+=up(raw*hi,S)
        elif L<418:
            c+=raw*lo//S
            d+=up(raw*hi,S)
        else:
            g+=raw*lo//S
            h+=up(raw*hi,S)
        p,t=expbox(-a-c-g)
        p=max(0,p-(b-a)-(d-c)-(h-g))
        # Coefficients of exp(W_1 z + W_2 z^2 + W_3 z^3).
        ll=hl=la=ha=0
        lb=hb=S
        low,high=cut[0]
        for k in range(1,top+1):
            ll,la,lb=la,lb,(a*lb+2*c*la+3*g*ll)//(k*S)
            hl,ha,hb=ha,hb,up(b*hb+2*d*ha+3*h*hl,k*S)
            left,right=cut[k]
            low+=lb*left//S
            high+=up(hb*right,S)
        # The expression decreases with Q=1-sigma, with slope in [-2,0].
        yield  (S-2*q+e-2*up(t*high,S)-2*S//10**14,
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
    print('Least normalized quadrature surplus in units of 10^-8',min(scaled))
    assert min(scaled)>950

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('5.727930e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('5.722640e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    print("Gap from the lower estimate",(q-Box('.23826376374314652418262625184414661')).fmt(43))
    assert q<Box('.238263763743146560360794')
    assert previous-q>Box('4.06e-22')
    assert q-Box('.23826376374314652418262625184414661')<Box('3.617817e-17')

if __name__=='__main__':
    check_cost()
    check_eta()
    check_large()
    verify_errors()
    check_integrals()
    check_balances()
