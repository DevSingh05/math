"""Certified checks (exact integers / Arb balls via python-flint).  Run:  <python with python-flint> -I certify.py
1. closed form for the chain value; 2. star value from a rational witness; 3. six-word (cw_2-type) laser value;
4. exact face certificates (integer weights) for every 3x3x3 stratum of border rank >= 4, and coefficient
   normalisation (incidence rank); 5. exact orbit dimensions; 6. identification N11 = upper triangular 2x2 algebra."""
import itertools, sys
from fractions import Fraction as Fr
from flint import arb, ctx, fmpz_mat, fmpq_mat, fmpq
ctx.prec=200
ok=True
def check(name,cond):
    global ok; ok&=bool(cond); print(('PASS ' if cond else 'FAIL ')+name)
log2=lambda x: arb(x).log()/arb(2).log()
def A(p): return arb(p.numerator)/arb(p.denominator) if isinstance(p,Fr) else arb(p)
def Hent(v):
    s=arb(0)
    for p in v:
        if p!=0: s-=A(p)*log2(A(p))
    return s
# ---------------- 1. chain value at the symmetric point of sum omega (general formula (2+2^(3/w))^(w/3))
w=arb(9)/4
val=(2+arb(2)**(3/w))**(w/3)
print('chain value (2+2^(4/3))^(3/4) =',val.str(20))
check('chain value > 3.0998', val>arb('3.0998'))
# the same number from the entropy expression with the optimal law c=(t/2,(1-t)/2,(1-t)/2,t/2), t=2^k/(1+2^k), k=3/w-1
k=3/w-1; t=arb(2)**k/(1+arb(2)**k); c=[t/2,(1-t)/2,(1-t)/2,t/2]
Hx=Hent([c[0]+c[1],c[2],c[3]]); Hy=Hent([c[0],c[1],c[2]+c[3]]); Hz=Hent([c[0],c[1]+c[2],c[3]]); Ht=Hent(c)
Gc=(1-w/3)*(Hx+Hy+Hz)+(w-2)*Ht
check('entropy expression equals (w/3) log2(2+2^(3/w))', (Gc-(w/3)*log2(2+arb(2)**(3/w))).abs_upper()<arb('1e-40'))
# threshold omega_0 with (2+2^(3/w))^(w/3)=3 : bracket it
f=lambda x: (2+arb(2)**(3/arb(x)))**(arb(x)/3)
check('f(2.15)<3<f(2.16)  (threshold omega_0 in (2.15,2.16))', f('2.15')<3 and f('2.16')>3)
# uniform law: G = s/2+1/2  -> rate >= 1/2+1/(2 omega) = 13/18
cu=[Fr(1,4)]*4
check('uniform law: all three marginal entropies equal 3/2 and H=2',
      all((Hent(m_)-arb(3)/2).abs_upper()<arb('1e-40') for m_ in ([cu[0]+cu[1],cu[2],cu[3]],[cu[0],cu[1],cu[2]+cu[3]],[cu[0],cu[1]+cu[2],cu[3]])) and (Hent(cu)-2).abs_upper()<arb('1e-40'))
# ---------------- 2. star value, rational witness c=(u,u,u,1-3u)
u=Fr(28855,100000); cs=[u,u,u,1-3*u]
H1=Hent([cs[0]+cs[3],cs[1],cs[2]]); Hs=Hent(cs)
Gs=arb(1)/4*(3*H1+Hs)
print('star: log2 value >=',Gs.str(15),' value >=',(arb(2)**Gs).str(15))
check('star value > 3.1497', arb(2)**Gs>arb('3.1497'))
check('star rate witness: 3H_1-2H>0 and (3/4 H_1+1/4 H)/(9/4) > 0.7356', (3*H1-2*Hs>0) and (Gs/(arb(9)/4)>arb('0.7356')))
# ---------------- 3. six-word type: classical laser value (27/4 * 2^w)^(1/3)
six=(arb(27)/4*arb(2)**w)**(arb(1)/3)
print('six-word laser value =',six.str(15)); check('six-word value > 3.178', six>arb('3.178'))
check('minimum of the three values is the chain value', val<six and val<arb(2)**Gs)
# ---------------- 4. faces
U=['000','111','222']; V=['012','120','201']; Wp=['021','210','102']
S={'N01':'012 021 102 111 120 200','N02':'012 021 102 110 111 200','N03':'002 011 020 101 112 200',
   'N04':'002 011 101 110 220','N05':'002 020 021 110 201','N06':'002 011 101 120 210','N07':'002 011 020 101 210',
   'N11':'002 020 101 210'}
S={k_:v.split() for k_,v in S.items()}
S['S2']=U+V; S['S4']=V+Wp; S['M21']=U+V+['021','102']; S['M22']=U+V+['021']
S['M31']=U+'012 021 102 120'.split(); S['M32']=U+'012 021 102'.split(); S['M34']=U+['012','021']
S['M35']=U+['012','120']; S['M37']=U+['012']
S['M41']=V+Wp+'002 020 111 200'.split(); S['M42']=V+Wp+'002 011 020 101 110 200'.split()
S['M43']=V+Wp+['000','111']; S['M44']=V+Wp+['001','010','100']; S['M45']=V+Wp+['000']
def wt(w_,word): return sum(w_[3*a+int(ch)] for a,ch in enumerate(word))
def find_weights(sup,F,box=(0,1,2,3)):
    for w_ in itertools.product(box,repeat=9):
        c0=wt(w_,F[0])
        if all(wt(w_,x)==c0 for x in F) and all(wt(w_,x)>c0 for x in sup if x not in F): return w_
    return None
def share(a,b): return [i for i in range(3) if a[i]==b[i]]
def kind(F):
    if len(F)==4:
        pr={}
        for a,b in itertools.combinations(F,2):
            s=share(a,b)
            if len(s)>1: return None
            if s: pr[(a,b)]=s[0]
        if len(pr)!=3 or sorted(pr.values())!=[0,1,2]: return None
        deg={x:0 for x in F}
        for a,b in pr: deg[a]+=1; deg[b]+=1
        return {(1,1,2,2):'chain',(1,1,1,3):'star'}.get(tuple(sorted(deg.values())))
    if len(F)==6:
        target=set(''.join(p) for p in itertools.permutations('012'))
        for a in itertools.permutations('012'):
            for b in itertools.permutations('012'):
                for c_ in itertools.permutations('012'):
                    if {a[int(x[0])]+b[int(x[1])]+c_[int(x[2])] for x in F}==target: return 'six'
    return None
def inc_rank(F): return fmpz_mat([[int(x[i]==str(j)) for i in range(3) for j in range(3)] for x in F]).rank()
for name,sup in S.items():
    found=None
    for r in (4,6):
        for F in itertools.combinations(sup,r):
            kd=kind(F)
            if kd and all(len({x[a] for x in F})==3 for a in range(3)):
                w_=find_weights(sup,list(F))
                if w_: found=(kd,F,w_); break
        if found: break
    good=found is not None and (found[0]=='six' or inc_rank(found[1])==4)
    check(f'{name}: face of type {found[0] if found else None}: {" ".join(found[1]) if found else ""}  weights x,y,z={found[2] if found else None}', good)
# ---------------- 5. orbit dimensions (rank of the infinitesimal GL_3^3 action), exact
def orbit_dim(coeffs):
    rows=[]
    for ax in range(3):
        for a in range(3):
            for b in range(3):
                row=[fmpq(0)]*27
                for (i,j,k_),cf in coeffs.items():
                    idx=[i,j,k_]
                    if idx[ax]==b:
                        idx[ax]=a; row[9*idx[0]+3*idx[1]+idx[2]]+=cf
                rows.append(row)
    return fmpq_mat(rows).rank()
def T(words,cf=1): return {tuple(int(ch) for ch in x):fmpq(cf) for x in words}
NIL={'N01':'012 021 102 111 120 200','N02':'012 021 102 110 111 200','N03':'002 011 020 101 112 200','N04':'002 011 101 110 220',
 'N05':'002 020 021 110 201','N06':'002 011 101 120 210','N07':'002 011 020 101 210','N08':'002 020 111 200',
 'N10':'002 011 020 101 110 200','N11':'002 020 101 210','N14':'002 010 021 100 201'}
dims={k_:orbit_dim(T(v.split())) for k_,v in NIL.items()}
print('nilpotent orbit dimensions:',dims)
check('N01 has orbit dimension 24 and every other concise nilpotent orbit has dimension <= 23', dims['N01']==24 and all(d<=23 for k_,d in dims.items() if k_!='N01'))
s1={}; 
for wd in U: s1[tuple(map(int,wd))]=fmpq(1)
for wd in V: s1[tuple(map(int,wd))]=fmpq(2)
for wd in Wp: s1[tuple(map(int,wd))]=fmpq(5)
check('a member of S1 (a,b,c)=(1,2,5) has GL-orbit dimension 25 (finite stabiliser modulo the trivially acting torus)', orbit_dim(s1)==25)
# ---------------- 6. N11 = structure tensor of upper triangular 2x2 matrices (letters: e11*e11=e11, e11*e12=e12, e12*e22=e12, e22*e22=e22)
# coordinates: x in (e11,e12,e22), y in (e11,e12,e22), z in dual (e11*,e12*,e22*)
U2={(0,0,0),(0,1,1),(1,2,1),(2,2,2)}
N11={tuple(map(int,x)) for x in NIL['N11'].split()}
hit=None
for fp in itertools.permutations(range(3)):
    for a in itertools.permutations(range(3)):
        for b in itertools.permutations(range(3)):
            for c_ in itertools.permutations(range(3)):
                img={tuple((a,b,c_)[pos][x[fp[pos]]] for pos in range(3)) for x in U2}
                if img==N11: hit=(fp,a,b,c_)
check(f'support of N11 = support of the upper triangular 2x2 algebra up to factor/label permutations {hit}', hit is not None)
check('incidence rank of N11 support is 4 (all nonzero coefficient choices are equivalent)', inc_rank(NIL['N11'].split())==4)
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
