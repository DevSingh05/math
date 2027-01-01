"""Twelve additional lists. Run with python3 -IB upper57.py."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
if not __debug__:
    raise RuntimeError('Use assertions for verification.')
root = Path(__file__).resolve().parent
src = run_path(str(root/'upper54.py'))
S,T,F,r,s,xi,up,expbox,lower,upper,rate,cdf,tailupper = [
    src[t] for t in ('S','T','F','r','s','xi','up','expbox',
                     'lower','upper','rate','cdf','tailupper')]
old = [(L,raw,m,d) for (L,raw,m),(_,_,d) in zip(src['lists'],src['M'])]
raw = S//10
m = raw*(1-xi**10)
old += [(47060000+147000*j,raw,m,10) for j in range(16)]
extra = [(49460000+305000*j+420000*max(0,j-8),2*raw,2*m,10)
         for j in range(12)]
all_lists = old+extra
assert len(old)==265 and len(all_lists)==277 and m>0
assert sum(a for _,a,_,_ in all_lists)*100<1257*S
assert all(381*T<=100*L<=541*T and (d<=5 or 397*T<=100*L)
           and (d in (2,3) or d==5 and 385*T<=100*L or d>=6)
           and d<=10 and F(m0,a)==1-xi**d for L,a,m0,d in all_lists)
assert all(494*T<=100*L<=541*T for L,_,_,_ in extra)
for group,Lmin in [((2,3),38192496),((5,),38501427),((6,7,8,9,10),39718671)]:
    assert min(L for L,_,_,d in all_lists if d in group)==Lmin
assert rate(F('-.8'))<xi**1200
# Large sizes, including the final unbounded range.
n=121
for b,t in [(150,-316),(240,-432),(360,-553),
            (470,-645),(560,-712),(630,-760),(None,-800)]:
    if b is None:
        assert t==-800 and n==631
    else:
        assert b>=n and rate(F(t,1000))<xi**(10*b)
    y=F(t-10,1000)
    slope=F('3.81')*n-4+y-sum(F(L,T)*F(a,S)*upper(-F(L,T)*y)
                               for L,a,m0,d in all_lists)
    print('Slope lower bound from size',n, int(slope))
    assert slope>160
    if b:n=b+1
assert F('12.57')*upper(-3*F('3.81'))<1
assert 2*upper(-3*F('4.51')-F('4.5'))/F('4.51') < F('1e-8')
assert 1-2*upper(-9)>F('.9997')

# Layer grid. Split the raw intensity of each new list into four quarters.
# Their discarded and retained masses are rational, enclosed at scale S.
def intensity(L,a,m0,d):
    ml,mh=m0//1,-((-m0)//1)
    assert ml<=m0<=mh
    return L,d,ml,mh,a-mh,a-ml
params=[intensity(*row) for row in old]
for L,a,m0,d in extra:
    assert a%4==0
    params.extend([intensity(L,a//4,m0/4,d)]*4)
G=1000
assert S%(G*T)==0 and S%(2*G*G)==0
incs=[expbox(-L*S//(G*T)) for L,d,*_ in params]
factors=[expbox(4*L*S//(5*T)) for L,d,*_ in params]
def next_layer():
    for j,((lo,hi),(v,w)) in enumerate(zip(factors,incs)):
        factors[j]=lo*v//S,up(hi*w,S)
def layer():
    # Return (lower and upper raw sums, lower and upper discarded
    # sums, discarded means by weight, averaged no-hit factor) per quarter.
    ul=uh=yl=yh=0
    y=[0]*11
    result=[]
    for j,((L,d,ml,mh,dl,dh),(lo,hi)) in enumerate(zip(params,factors)):
        zl,zh=ml*lo//S,up(mh*hi,S)
        if j>=len(old):
            assert zl>0
            # (1-exp(-z))/z decreases.
            fl=expbox(-uh)[0]*(S-expbox(-zh)[1])//zh
            fh=up(expbox(-ul)[1]*(S-expbox(-zl)[0]),zl)
            assert 0<fl<=fh
        ul+=zl
        uh+=zh
        y[d]+=dl*lo//S
        yl+=dl*lo//S
        yh+=up(dh*hi,S)
        if j>=len(old):
            result.append((ul+yl,uh+yh,yl,yh,y.copy(),fl,fh))
    assert sum(y)==yl
    return result

# All probability and price calculations below are in units of 1/S.
xi_lo=[S]
for j in range(8000):
    xi_lo.append(xi_lo[-1]*434//435)
def clip(k,q):
    h=xi_lo[k]
    return min(S,max(0,(h-q)*S*S//(h*(S-xi_lo[10]))))
def signed(k,q):
    return 2*clip(k,q)-S
def average(row,prices):
    # Compound Poisson mass at the left endpoint, lower recursion.
    # Any omitted k is charged zero unsigned price.
    p=[expbox(-row[3])[0]]
    z=[(d,d*u) for d,u in enumerate(row[4]) if u]
    for k in range(1,len(prices)):
        p.append(sum(u*p[k-d] for d,u in z if d<=k)//(k*S))
    return 2*sum(t*a//S for t,a in zip(prices,p))-S
marks=[(7,0),(5,4),(0,16)]
def check_grid():
    sums=[0]*len(extra)
    transfer=[[[0]*121 for _ in marks] for _ in extra]
    left=layer()
    for i in range(-800,3000):
        a,b=i*S//G,(i+1)*S//G
        next_layer()
        right=layer()
        q=-((-rate(F(i+1,G))*S)//1)
        short=expbox(-381*b//100)[0]
        long_lo,long=expbox(-381*a//100)
        # e^(3.81 x) Y_i decreases, including at negative x.
        hlow,hhigh=expbox(381*b//100)[0],expbox(381*a//100)[1]
        marked=[[0,0]+[signed(10*(n-1)-discount,q) for n in range(2,121)]
                for discount,delta in marks]
        if i < -50:
            # Use the largest prefix, enlarged to include interval errors.
            # Each discarded mean is below its own lower bound plus
            # the sum of the upper minus lower errors over all weights.
            _,_,yl,yh,y,_,_=left[-1]
            cgf=sum((z+yh-yl)*(expbox(d*S//10)[1]-S)
                    for d,z in enumerate(y) if d)
            k=(cgf+9*S*S)*10//(S*S)
            assert q<xi_lo[k+10]
        else:
            prices=[]
            for k in range(380):
                u=clip(k,q)
                if u==0:break
                prices.append(u)
        for j,(L,_,_,_) in enumerate(extra):
            def exponent(x):
                return (4*T-L)*x//T-x*x//(2*S)
            left_ex,right_ex=exponent(a),exponent(b)
            assert left_ex>right_ex
            f_lo,f_hi=expbox(right_ex)[0],expbox(left_ex)[1]
            # Averaging the four quarters is deferred to the end.
            for k in range(4*j,4*j+4):
                score=9997*S//10000 if i < -50 else average(left[k],prices)
                assert -S<=score<=S
                if score>=0:
                    sums[j]+=score*left[k][5]*f_lo//(S*S)
                else:
                    sums[j]+=score*right[k][6]*f_hi//(S*S)
            # Use the full prefix in the transfers. Bound the density
            # at both endpoints from below and across the panel from above.
            l,h=left[4*j+3],right[4*j+3]
            low,high=hlow*h[2]//S,up(hhigh*l[3],S)
            for z,((_,delta),scores) in enumerate(zip(marks,marked)):
                la=expbox(left_ex-delta*a//100-l[1])[0]
                lb=expbox(right_ex-delta*b//100-h[1])[0]
                bound=expbox(left_ex-delta*a//100-h[0])[1]
                term=[0]*121
                for n in range(2,121):
                    la,lb=la*long_lo//S,lb*short//S
                    bound=up(bound*long,S)
                    score=scores[n]
                    term[n]=score*(min(la,lb) if score>=0 else bound)//S
                # Recurse on the entire integrand.
                v=0
                for n in range(120,1,-1):
                    v=term[n]+v*(low if v>=0 else high)//(n*S)
                    transfer[j][z][n]+=v
        left=right
    scale=G*S
    print('Normalized increments before right tail, lower in millionths',
          *[x*10**6//(4*scale) for x in sums])
    print('Least transfer rectangles by mark before right tail, lower in millionths',
          *[min(min(row[z][2:]) for row in transfer)*10**6//scale for z in range(3)])
    net=[F(total,4*scale)-upper(-3*(F(L,T)-4)-F('4.5'))/(F(L,T)-1)
         for total,(L,_,_,_) in zip(sums,extra)]
    print('Least normalized increment after right tail, lower in millionths',
          int(min(net)*10**6))
    assert min(net)>F('.00006')
    assert min(min(row[2:]) for pair in transfer for row in pair)>2*scale//10**6

# Reuse the certified old linear term less the old quadratic from upper56.py.
# Add all twelve new linear terms. Deduct every ordered pair with
# at least one new index, including the new diagonal.
def expo(l):
    return -4*(1+r)*l+s*s*l*l/2
x=F('-1.99996270492')
assert tailupper(x)<1-xi**10
def lin(L,a,m0,d):
    l=F(L,T)
    y=(x-s*(4+r*l))/r
    assert y<0 and d==10
    return F(a,S)*lower(expo(l))*F(cdf(y*S//1),S)
def pair(i,j):
    return F(i[1]*j[1],S*S)*upper(expo(F(i[0]+j[0],T)))
linear=sum(lin(*i) for i in extra)
quadratic=sum(pair(i,j) for i in extra for j in all_lists)
quadratic+=sum(pair(i,j) for i in old for j in extra)
print('Linear addition lower, quadratic charge upper, in units of 10^-30',
      int(linear*10**30),int(quadratic*10**30)+1)
eta=F('6.21270438952e-17')
eta0=F('6.2123206e-17')
assert eta0+linear-quadratic>eta
with redirect_stdout(StringIO()):
    env=run_path(str(root/'prices.py'))
p,B=env['p'],env['Box']
old_bound=p-p/(32*(1-B(eta0)))
new_bound=p-p/(32*(1-B(eta)))
print('Upper expression',new_bound.fmt(43))
print('Improvement', (old_bound-new_bound).fmt(43))
check_grid()
assert linear*10**30>3837895254 and quadratic*10**30<6
assert old_bound-new_bound>B('2.94977e-23')
assert new_bound<B('.238263763743146560323534344')
