"""Single-form entropy and complementary ranks, Section 42."""
from pathlib import Path
from runpy import run_path
if not __debug__:
    raise RuntimeError("Run without optimization so all comparisons are checked.")
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    env=run_path(str(Path(__file__).with_name('flags.py')))
for name in ('F','R','Rh','tail','k','kh','tau','tauh','z','zh','D','Dh',
             'v12','v41','l2','show','p','ph'):
    globals()[name]=env[name]
mu,lam,t=map(F,('.0002','1.67e-12','2.89e-15'))
tp=t/F('.999')
s,sh=tail('3.85')
Q,Qh=k/(sh-R),kh/(s-Rh)
assert 1<Q<Qh<282
assert Q*(tail('3.847')[0]-tauh)>max(zh,kh+225*(tauh-R))
assert Q*(tail('2.1')[0]-tail('2.25')[1])>zh
W=env['W']
W.__globals__['A']=F(225)
a=F('.06')
w0=W('W(4R)',2*R,2*Rh,'3.832','3.834','.0056')
w1=W('W(.005)',F('.0025'),F('.0025'),'2.807','2.808','.00042')
W('W(.12)',a,a,'1.5547','1.5548','5e-6')
W('W(.41)',F('.205'),F('.205'),'.82388','.82390','4.7e-7')
assert z-4*Rh>w0+mu and z-F('.005')>w1+mu and v12>w1+mu
assert t+F('1e-8')<tau
assert tail('7.81')[1]<F('.99')*t and tail('.11')[0]>F('.4562')
assert tail(6)[1]<F('1e-9') and 1-tail('1.7')[1]>F('.95')
assert tail('.026')[1]<F('.49') and 1-tail('.124')[1]>F('.549')
assert tail('1.2')[1]<F('.12') and tail('1.05')[0]>F('.14')
assert tail('3.1')[1]<F('.01')*F('.119') and tail('4.6')[1]<F('1e-5')
def average(lower,flag):
    return (F(lower)+F(flag)+F('.99999'))/2
assert average('.549','.4562')>F('1.0025')
assert average('.43','.95')>F('1.0025')
assert average('.43','.4562')>F('.943')
assert 1000*F('1.0025')+F('.5')<=1003
assert F('.00224')**2>F('1e-5')/2
assert F('.0005')*(11+1/l2)+F('.50224')<F('.50854')
assert D*F('.0005')>F('.000015') and z>F('.000015')
ell,top=F('5e-6'),F('4.7e-7')
m0=(ell-top)/F('.29')
assert F('.003')-lam>m0+F('.5')*mu
assert v12>ell+m0*F('.12')+mu
assert v41>F('.0000137')>F('.0000125')>top+F('.057')*mu
assert F('.0025')*mu>top
assert (282+1003*mu)*tp<(1-10**5*tp)*lam*(F('.49')-2*Rh)
loss,lossh=lam*R/(32*Dh),lam*Rh/(32*D)
show('new lower expression',31*p/32-lossh,31*ph/32-loss,36)
show('remaining loss from 31p/32',loss,lossh,36)
assert lossh<F('5.275e-17') and F('4.92e-10')>294*lam
assert 31*p/32-lossh>F('.238263763743146508053593199323306414')
assert F('.23826376374314656056814913385')-(31*p/32-lossh)<F('5.252e-17')
print("All rational checks passed.")
