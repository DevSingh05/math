"""Compare the two consecutive upper expressions with the same entropy root."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from walk import width_precision, need
from lists import MIX, D, S, exp_interval

p, _ = width_precision()
reward = [sum(Q(m*exp_interval(-8*(400+i)*S//100)[j], D*S)
              for i,m in enumerate(MIX,1)) for j in range(2)]
need(len(MIX)==128 and S%100==0 and 0<reward[0]<=reward[1]<1,'old parameters')
x,y=reward
actual=x-x*x/2,y-y*y/2+y**3/6
printed=(Q('3.0286e-17'),)*2
current=(Q('3.030072e-17'),)*2
need(printed[0]<actual[0]<=actual[1]<current[0]<Q(31,32),'fraction order')
def threshold(interval):
    return tuple(p[j]*(1-1/(32*(1-interval[1-j]))) for j in (0,1))
def show(name,pair):
    l,u=pair
    a,b=int(l*10**38),int(u*10**38)+1
    need(Q(a,10**38)<l<=u<Q(b,10**38),'decimal bounds')
    print(name,'in (0.%038d, 0.%038d)'%(a,b))
show('v17 fraction from 128 lists',actual)
new=threshold(current)
show('v18 upper',new)
for label,baseline,low,high in [('printed',printed,'1.13e-22','1.14e-22'),
                                ('128 lists',actual,'1.07e-22','1.08e-22')]:
    a,b=threshold(baseline)
    show('v17 upper, '+label,(a,b))
    gain=a-new[1], b-new[0]
    need(Q(low)<gain[0]<=gain[1]<Q(high),'upper bound comparison')
    show('decrease from '+label,gain)
