"""Generate coordinates for the support of three tensors in the standard basis."""
from itertools import product
from math import sin,cos,pi
from random import Random
def line(a,b):return 'M%.2f %.2fL%.2f %.2f'%(*a,*b)
def mix(a,b,t):return tuple(y*t+x*(1-t) for x,y in zip(a,b))
def mark():
 return '''<svg viewBox="0 0 36 36" width="34" height="34" aria-hidden="true"><g fill="#e51d60"><circle cx="17" cy="6" r="5.6"/><circle cx="6" cy="26" r="5.6"/><circle cx="29" cy="26" r="5.6"/></g><path d="M17 9 Q17 24 7 26 Q18 23 28 26 Q19 24 17 9" fill="#e51d60"/></svg>'''
def sculpture(mode):
 points={(i,j,k):(223+172*i-134*j,237+66*i+85*j-190*k) for i,j,k in product(range(2),repeat=3)}
 active={'W':[(0,0,1),(0,1,0),(1,0,0)],'GHZ':[(0,0,0),(1,1,1)],'Product':[(0,0,0)]}[mode]
 if mode!='W':points={(i,j,k):(208+164*i-100*j,190+71*i+116*j-134*k) for i,j,k in points}
 art=f'''<svg viewBox="0 0 486 420" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="Nonzero positions of the {mode} tensor in pink"><defs>
 <radialGradient id="cherry{mode}" cx=".29" cy=".19" r=".86"><stop stop-color="#ffb3c4"/><stop offset=".28" stop-color="#ff6b97"/><stop offset=".62" stop-color="#ff276c"/><stop offset=".9" stop-color="#d81655"/><stop offset="1" stop-color="#bd104a"/></radialGradient>
 <radialGradient id="stone{mode}" cx=".33" cy=".2" r=".8"><stop stop-color="#fff"/><stop offset=".64" stop-color="#f8e9f0"/><stop offset="1" stop-color="#dfcbd1"/></radialGradient></defs>'''
 for k,a in points.items():
  for j,b in points.items():
   if k<j and sum(x!=y for x,y in zip(k,j))==1:
    art+=f'<path d="{line(a,b)}" stroke="#a17f8e" stroke-width="1.1" stroke-dasharray="4 4"/>'
 if mode=='W':
  tri=[points[k] for k in active]
  for a,b,c in zip(tri,tri[1:]+tri[:1],tri[2:]+tri[:2]):
   t=''
   for i in range(1,44):
    p=i/44
    t+=line(mix(a,b,p),mix(a,c,1-p))
   art+=f'<path d="{t}" stroke="#f42970" stroke-opacity=".68" stroke-width=".87" fill="none"/>'
 for k in sorted(points,key=lambda x:x in active):
  x,y=points[k];on=k in active
  radius=23 if on else 7.5
  if on:art+=f'<circle cx="{x}" cy="{y}" r="30" fill="none" stroke="#ffadc7" stroke-width=".9"/>'
  art+=f'<circle cx="{x}" cy="{y}" r="{radius}" fill="url(#{"cherry" if on else "stone"}{mode})" stroke="{"#f1296c" if on else "#b99fa9"}" stroke-width=".65"/>'
  if on:
   xx=x+39 if x>230 or k==(0,0,1) else x-39
   art+=f'<text x="{xx}" y="{y+5}" font-family="monospace" font-size="14" fill="#8a1241" text-anchor="{"start" if xx>x else "end"}">{"".join(map(str,k))}</text>'
 return art+'</svg>'
def thumb(kind):
 out='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 104 78" aria-hidden="true">'
 if kind=='balls':
  for x,y in [(52,23),(35,52.445),(69,52.445)]:
   out+=f'<circle cx="{x}" cy="{y}" r="19.63" stroke="#b7245b" stroke-width="1.3" fill="#ff3980" fill-opacity=".1"/>'
 elif kind=='primes':
  for i,n in enumerate((15,14,13)):
   for j in range(n):
    x=16+j*5.2; y=26+i*13
    out+=f'<circle cx="{x:.1f}" cy="{y}" r="1.9" fill="#5a3ab9"/>'
 elif kind=='walk':
  r=Random(13);x,y=52,32;out+='<path d="M52 32'
  for _ in range(92):
   u,v=r.choice([(1,0),(0,1),(-1,0),(0,-1)])
   x=min(91,max(13,x+u*5));y=min(68,max(8,y+v*5))
   out+=f'L{x} {y}'
  out+='" stroke="#18685a" fill="none" stroke-width="1.5"/><circle cx="52" cy="32" r="3" fill="#138273"/>'
 elif kind=='shuffle':
  for j,p in enumerate((3,0,5,1,4,2)):
   x,y=17+j*14,17+p*14
   out+=f'<path d="M{x} 17 C{x} 36 {y} 42 {y} 61" stroke="#90521b" opacity=".86" stroke-width="1.45" fill="none"/><circle cx="{x}" cy="17" r="2.25" fill="#804114"/><circle cx="{y}" cy="61" r="2.25" fill="#804114"/>'
 return out+'</svg>'
