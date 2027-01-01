"""Two retention probabilities. Run with Python 3, assertions enabled."""
from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
M = [
    1340844363, 1801252363, 2644820636, 2861369727, 3634062636, 3736105818, 4468722727,
    4489746909, 5193406818, 5150925000, 5832108545, 5737608090, 6400931909, 6262735818,
    6911776272, 6736278454, 7373874818, 7166125545, 7794575181, 7558627545, 8179859636,
    7918986363, 8534561454, 8251471909, 8862690454, 1190786484, 7926481461, 1311117077,
    8161808219, 1421606118, 8380761415, 1522939497, 8584897808, 1615813835, 8775578219,
    1700828036, 8954011141, 1778537260, 9121241598, 1849464063, 9278205936, 1914087488,
    9425720639, 1972832054, 9564504200, 2026111552, 9695231598, 2074263378, 9818468995,
    2117635981, 9934749771, 2156534109, 10044531187, 2191219132, 10148259589, 2221963150,
    10246294246, 2248994794, 10338983561, 2272542739, 10426654109, 2292770228, 10509610684,
    2309884109, 10588081963, 2324058584, 10662329223, 2335435159, 10732559269, 2344175981,
    10798975707, 2350411095, 10861771232, 2354272511, 10921115251, 2355855205, 10977180867,
    2355286986, 11030101278, 2352678264, 11080012648, 2348111278, 11127062648, 2341684383,
    11171353744, 2333479771, 11213011963, 2323583105, 11252133515, 2312073789, 11288825068,
    2299020730, 11323175525, 2284498356, 11355273881, 2268573287, 2476839771,
]
lists = [(L,12100*m*S//10**15,(110 if L<395 else 219)*m*S//10**15)
         for L,m in zip([*range(370,395),*range(398,470)],M)]
assert len(lists)==len(M)==97
assert sum(raw for L,raw,m in lists)<7*S
assert min(m for L,raw,m in lists)>14*S//10**5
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



xi=F(109,110)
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

crossings=[0,0,194,171,153,139,126,116,106,97,89,82,75,69,63,57,51,
           46,41,36,32,27,23,19,15,11,7,3,0,-4,-7,-10,-14]
groups=[(55,-75),(90,-141),(140,-210),(200,-276),(300,-363),(450,-466),
        (650,-577),(900,-692),(1200,-809),(1600,-942),(2000,-1059),
        (2400,-1164),(2650,-1225),(2800,-1261),(2950,-1295),
        (3080,-1324),(None,-1337)]
def check_large():
    assert xi**6161<F(1,2**81)
    assert xi**120<F(7,20)
    for j in range(2,33):
        assert rate(F(crossings[j],1000))<xi**(2*j)
        if j>2:assert crossings[j]<crossings[j-1]
    n=33
    gaps=[]
    for end,u in groups:
        t=F(u,1000)
        val=xi**(2*end) if end else xi**6280
        assert rate(t)<val,(n,float(rate(t)/val))
        A=F(370,100)*n-4
        z=cap(t)
        slope=A+t-F(469,100)*z
        assert slope>0,(n,float(slope))
        def interval(i):
            a,b=F(i,2000),F(i+1,2000)
            ex=(A+t)*a-b*b/2-z*(upper(F(469,100)*b)-1)
            return lower(min(ex,4))
        gap=slope*sum(interval(i) for i in range(300))/2000
        gaps.append(gap)
        assert gap>5,(n,float(gap))
        if end:n=end+1
    print('Least large-count ratio, lower in hundredths',int(min(gaps)*100))

def powers(x):
    # Bounds on exp(-Lx) for each successive length.
    assert x%100==0
    a,b=expbox(-370*x//100)
    l,h=expbox(-x//100)
    old=370
    for L,raw,m in lists:
        for _ in range(L-old):
            a,b=a*l//S,up(b*h,S)
        old=L
        yield a,b

def check_balances():
    G=500
    out=[[0]*33 for _ in lists]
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
    for i in range(-8*G//10,4*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        short=right[0][4]
        long=left[0][5]
        for idx in range(len(lists)):
            x,y=right[idx][0],left[idx][1]
            u,v=right[idx][2],left[idx][3]
            low=expbox(4*b-b*b//(2*S)-y)[0]*right[idx][4]//S
            high=up(expbox(4*a-a*a//(2*S)-x)[1]*left[idx][5],S)
            lo=0
            poly=[0]*33
            for j in range(32,1,-1):
                edge=crossings[j]*(S//1000)
                lo=(S if b<=edge else -S)+min(u*lo,v*lo)//(S*j)
                poly[j]=lo
            for j in range(2,33):
                low,high=low*short//S,up(high*long,S)
                out[idx][j]+=min(poly[j]*low,poly[j]*high)//S
        left=right
    assert 7*upper(-F('3.7')*4)<1
    assert 2*upper(-F('3.4')*4)*10**6<F('3.4')
    result=min(min(y[2:]) for y in out)//G
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)
    assert result>5*S//10**4
def check_eta():
    xs=[F('-2.36189444659'),F('-2.09469237937')]
    for d in (1,2):assert tailupper(xs[d-1])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    ls=[(F(L,100),F(raw,S),xs[int(L>=395)]) for L,raw,m in lists]
    linear=sum(raw*lower(expo(l))*F(cdf(((x-4*s)/r-l*s)*S//1),S) for l,raw,x in ls)
    quad=sum(raw*n*upper(expo(l+k))/2 for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-25',int((linear-quad)*10**25))
    assert linear-quad>F('5.722640e-17')

# Approximate breakpoints, each checked on both sides below.
points = [
    265022048199, 231490808391, 210375142268, 194604525479, 181867288081, 171102705630,
    161731436068, 153400726396, 145879079677, 139005985755, 132665360555, 126770398448,
    121254402664, 116064961817, 111160102644, 106505662892, 102073446207, 97839894476,
    93785112139, 89892135744, 86146378044, 82535198701, 79047568351, 75673802603,
    72405349124, 69234615536, 66154829042, 63159920989, 60244431202, 57403428148,
    54632441881, 51927407360, 49284616281, 46700675914, 44172473764, 41697147071,
    39272056394, 36894762614, 34563006860, 32274692895, 30027871627, 27820727438,
    25651566074, 23518803888, 21420958264, 19356639063, 17324540961, 15323436572,
    13352170261, 11409652566, 9494855153, 7606806252, 5744586506, 3907325211,
    2094196876, 304418096, -1462755316, -3208030945, -4932082183, -6635550433,
    -8319047144, -9983155676, -11628433034, -13255411451, -14864599872, -16456485311,
    -18031534123, -19590193170, -21132890924, -22660038469, -24172030458, -25669245987,
    -27152049420, -28620791158, -30075808357, -31517425597, -32945955518, -34361699405,
    -35764947743, -37155980741, -38535068815, -39902473052, -41258445641, -42603230284,
    -43937062575, -45260170369, -46572774118, -47875087200, -49167316223, -50449661313,
    -51722316388, -52985469420, -54239302678, -55483992962, -56719711826, -57946625784,
    -59164896514, -60374681043, -61576131932, -62769397444, -63954621709, -65131944880,
    -66301503277, -67463429536, -68617852736, -69764898532, -70904689276, -72037344137,
    -73162979208, -74281707619, -75393639632, -76498882748, -77597541793, -78689719013,
    -79775514156, -80855024558, -81928345219, -82995568880, -84056786098, -85112085309,
    -86161552904, -87205273286, -88243328934, -89275800466, -90302766689, -91324304660,
    -92340489735, -93351395623, -94357094431, -95357656714, -96353151519, -97343646431,
    -98329207609, -99309899835,
]
weights=(41,216,27,272,27,216,41)
def quadrature():
    # Rule on seven equidistant nodes is exact through degree seven.
    for j in range(8):
        assert sum(w*F(k,6)**j for k,w in enumerate(weights))==F(840,j+1)
    assert len(points)==134
    assert rate(F('-0.1'))<xi**134
    assert F(cdf(-F(35,64)*S//1),S)>xi**135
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
    for j in range(134,0,-1):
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
    assert 1+2*110*F('.02')*F('3.3')<16
    assert 7*upper(F('.6'))<13
    assert 16*upper(F('.5002')+13*F('.005'))<30
    assert upper(F('.52'))<2
    assert 2*upper(F('-17.5'))/6<F('1e-6')
    assert 3*upper(8)<9000
    assert rate(-1)<F('1e-14') and tailupper(-F('8.21875'))<F('1e-14')
    assert upper(1)<3 and upper(-40)<F('1e-14')
    for i in range(-100,-10):
        W=7*upper(-F('4.69')*F(i,100))
        n=int(2*W)+41
        assert n>2*W+40 and rate(F(i+1,100))<xi**(2*n)
    ratio=F('.1')
    quad=2*(30*F('1.1')+2*F('12.9'))*ratio**8/(1-ratio)
    proxy=4*F('1e-14')*9000/F('.00014')
    holes=2*134*17*F('1e-12')
    assert quad+proxy+holes+F('1e-6')<F('5e-6')

xi_lo,xi_hi=[S],[S]
for _ in range(135):
    xi_lo.append(109*xi_lo[-1]//110)
    xi_hi.append(up(109*xi_hi[-1],110))

def values(kind,x):
    if kind==0:
        q=cdf(S//4+255*x//32)
        assert q>xi_hi[135]
        top=134
        while top and xi_hi[top]<=q:top-=1
        cut=[(max(0,xi_lo[k]-q),xi_hi[k]-q) for k in range(top+1)]
    u=v=0
    a=b=c=d=0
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
        if L<395:
            a+=raw*lo//S
            b+=up(raw*hi,S)
        else:
            c+=raw*lo//S
            d+=up(raw*hi,S)
        p,t=expbox(-a-c)
        p=max(0,p-(b-a)-(d-c))
        # Coefficients of exp(W_1 z + W_2 z^2).
        la=ha=0
        lb=hb=S
        low,high=cut[0]
        for k in range(1,top+1):
            la,lb=lb,(a*lb+2*c*la)//(k*S)
            ha,hb=hb,up(b*hb+2*d*ha,k*S)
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
    eta=Box('5.722640e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('5.675190e-17')))
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression",(previous-q).fmt(43))
    print("Gap from the lower estimate",(q-Box('.23826376374314652415137625184414661')).fmt(43))
    assert q<Box('.238263763743146560361201')
    assert previous-q>Box('3.6469e-21')
    assert q-Box('.23826376374314652415137625184414661')<Box('3.62099e-17')

if __name__=='__main__':
    check_cost()
    check_eta()
    check_large()
    verify_errors()
    check_integrals()
    check_balances()
