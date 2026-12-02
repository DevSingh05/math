from mpmath import *
mp.dps=60
Lam=sqrt(7*zeta(3)); h=mpf(1)/2
cs=Lam/(4*sqrt(pi*log(2)))
E=lambda a:(2*psi(0,h)-psi(0,h+a)-psi(0,h-a))/2
g0=lambda a: 1/sqrt(E(a))-1/(Lam*a)
Eu=lambda u:(2*psi(0,h)-psi(0,1-u*u)-psi(0,u*u))/2
g=lambda u:(1/sqrt(Eu(u))-1/(Lam*(h-u*u)))*2*u
e=mpf('1e-15')
I=quad(g0,[e,mpf('1e-8'),mpf('1e-4'),mpf('1e-2'),mpf(1)/4])+quad(g,[mpf('1e-25'),mpf('0.1'),h])
print('I',nstr(I,15),'c=',nstr(log(h/cs)/Lam+I,15))
