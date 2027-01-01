"""Finite comparisons in the projection example and the printed interval."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

w = [1, 2]
# In units of log(2), with the two small types followed by the large one.
prob = [Q(1,6), Q(1,12)]
large = Q(3,4)
assert sum(prob)+large == 1
B = sum(p*x for p,x in zip(prob,w))
assert B == Q(1,3) and large/B == Q(3,2)**2

# Scale u by s and the coefficients by 2*mu.
def enters(k):
    return 1/(large*k+sum(p*min(k,x) for p,x in zip(prob,w)))


assert enters(1)==1 and enters(2)==Q(6,11)>Q(1,2)
for n in range(1, 201):
    u=Q(n,100)
    values=[u*k for k in w]
    active=[u>enters(k) for k in w]
    z=(Q(1)-sum(p*v for p,v,on in zip(prob,values,active) if not on))
    z/=Q(1)-sum(p for p,on in zip(prob,active) if not on)
    projected=[max(0,v-z) for v in values]
    residual=[v-1-y for v,y in zip(values,projected)]
    shift=sum(p*y for p,y in zip(prob,residual))/large
    assert all((a>0)==on for a,on in zip(projected,active))
    assert all(y+shift<=0 and a*(y+shift)==0
               for a,y in zip(projected,residual))
print("First activation 6/11 and second activation 1, in units of s")
print("Projection conditions checked at 200 rational parameters")

old_lower=Q("0.23826376374314652447425125184414661")
new_lower=Q("0.23826376374314652447756375184414661")
new_upper=Q(".238263763743146560323534344")
assert new_lower-old_lower==Q("3.3125e-21")
assert new_upper-new_lower<Q("3.584598e-17")
print("Lower increase",new_lower-old_lower)
print("Width using the printed bounds",new_upper-new_lower)
