// Exact decimal-window search. All divisibility and endpoint tests use BigInt.
// The decimal grid and sieve are checked limits; exceeding a limit aborts.
const grid = 10n ** 80n;
const ten = Array.from({length: 82}, (_, i) => 10n ** BigInt(i));
const width = n => n.toString().length;
const gcd = (a, b) => { while (b) [a,b] = [b,a%b]; return a; };
function tenPart(n) {
  let t = 1n;
  while (n % 10n === 0n) { n /= 10n; t *= 10n; }
  return t;
}
function root(n) {
  if (n < 2n) return n;
  let a = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  while (true) {
    const b = (a+n/a)/2n;
    if (b >= a) return a;
    a = b;
  }
}
let primes = [], sieveMax = 0;
function ensurePrimes(n) {
  if (n <= sieveMax) return;
  if (n > 10000000) throw Error('Sieve bound exceeded: '+n);
  sieveMax = Math.min(10000000, Math.max(n, 1000, sieveMax*2));
  const composite = new Uint8Array(sieveMax+1);
  for (let p=2;p*p<=sieveMax;p++) if (!composite[p])
    for (let j=p*p;j<=sieveMax;j+=p) composite[j]=1;
  primes=[];
  for (let p=2;p<=sieveMax;p++) if (!composite[p]) primes.push(p);
}
function isPrime(n) {
  if (n<2n) return false;
  const h=root(n);
  if (h > 10000000n) throw Error('Primality limit exceeded: '+n);
  ensurePrimes(Number(h));
  for (const p of primes) {
    if (BigInt(p)>h) break;
    if (!(n%BigInt(p))) return false;
  }
  return true;
}
function extend(ds, p, e) {
  const out=[];
  for (let i=0,f=1n;i<=e;i++,f*=p)
    for (const d of ds) out.push(f*d);
  return out;
}
function data(ds, m) {
  const H=ten[width(m)];
  if (H === undefined || H/10n>grid) throw Error('Decimal grid exceeded');
  let sum=0n;
  for (const d of ds) sum+=d*(H/ten[width(d)]);
  return [sum,H];
}
function windows(ds,m,lo,hi) {
  let w=0n;
  const jumps=new Map([[hi,0n]]);
  for (const j of ds) {
    const pow=ten[width(j)-1], point=j*(grid/pow), term=m/j*pow;
    if (point<=lo) w+=term;
    else {
      w+=10n*term;
      if(point<hi) jumps.set(point,(jumps.get(point)||0n)+9n*term);
    }
  }
  const out=[];
  for (const next of [...jumps.keys()].sort((a,b)=>a<b?-1:1)){
    out.push([lo,next,w]);
    w-=jumps.get(next);
    lo=next;
  }
  return out;
}
// Enumerate p with S(m*p^2) integral by solving quadratics on digit intervals.
function squareCandidates(ds,m,first,last) {
  const cuts=new Set([first,last+1n]);
  for (const d of ds) for (const e of [1n,2n]) {
    const end=d*last**e;
    for(let t=ten[width(d*first**e)]; t<=end; t*=10n) {
      const u=(t-1n)/d;
      cuts.add((e===1n?u:root(u))+1n);
    }
  }
  const bounds=[...cuts].sort((a,b)=>a<b?-1:1), out=[];
  for (let i=1;i<bounds.length;i++) {
    const a=bounds[i-1], b=bounds[i]-1n, H=10n**BigInt(width(m*a*a));
    const [A,B,C]=[1n,a,a*a].map(t=>ds.reduce((s,d)=>s+d*(H/(10n**BigInt(width(d*t)))),0n));
    const zlo=(A+B*a+C*a*a+H-1n)/H, zhi=(A+B*b+C*b*b)/H;
    for(let z=zlo;z<=zhi;z++) {
      const disc=B*B+4n*C*(z*H-A), r=root(disc);
      if(r*r!==disc || (r-B)%(2n*C)) continue;
      const p=(r-B)/(2n*C);
      if(p>=a && p<=b && p%2n && p%5n && isPrime(p)) out.push(p);
    }
  }
  return out;
}
function classify(cap, aStart=0, aStop=cap) {
  const solutions=new Map();
  let exactChecks=0;
  function visit(m,ds,last,lo,hi) {
    const room=Math.floor(cap/ds.length);
    const H=ten[width(m)];
    if(H===undefined || H/10n>grid) throw Error('Decimal grid exceeded');
    const X=m*(grid/(H/10n));
    if(room===1 && (X<lo || X>=hi)) return;
    const [A]=data(ds,m);
    if(lo<=X && X<hi) {
      exactChecks++;
      if(A%H===0n) solutions.set(String(m),String(A/H));
    }
    if(room<2) return;
    for(const [left,right,w] of windows(ds,m,lo,hi)) {
      const scale=tenPart(w);
      if(grid%scale!==0n) throw Error('Decimal correction exceeds grid');
      const bound=(right*scale-1n)/grid;
      if(bound<=last) continue;
      if(room<=3 && bound-last>40n) {
        const den=10n*m*grid;
        const zlo=(A*den+left*w*H+H*den-1n)/(H*den);
        const zhi=(A*den+right*w*H-1n)/(H*den);
        for(let z=zlo;z<=zhi;z++) {
          const num=10n*(z*H-A), divisor=H*w, g=gcd(num,divisor);
          const p=num/g, b=divisor/g;
          if(p<=last || p>bound || p%2n===0n || p%5n===0n || tenPart(b)!==b || !isPrime(p)) continue;
          visit(m*p,extend(ds,p,1),p,left,right);
        }
        if(room===3)
          for(const p of squareCandidates(ds,m,last+1n,bound))
            visit(m*p*p,extend(ds,p,2),p,left,right);
        continue;
      }
      if (bound>10000000n) throw Error('Prime enumeration exceeds limit: '+[m,last,bound,room]);
      ensurePrimes(Number(bound));
      for(const q of primes) {
        if(q>Number(bound)) break;
        const p=BigInt(q);
        if(p<=last || q===5) continue;
        const threshold=p*(grid/scale);
        const lower=left>threshold?left:threshold;
        for(let e=1,f=p;e<room;e++,f*=p) {
          const n=m*f;
          if((e+1)*ds.length*2>cap) {
            const D=ten[width(n)-1];
            if(D===undefined || D>grid) throw Error('Decimal grid exceeded');
            const actual=n*(grid/D);
            if(actual<lower || actual>=right) continue;
          }
          visit(n,extend(ds,p,e),p,lower,right);
        }
      }
    }
  }
  for(let a=aStart;a<Math.min(aStop,cap);a++)
    for(let b=0;(a+1)*(b+1)<=cap;b++)
      visit(2n**BigInt(a)*5n**BigInt(b),extend(extend([1n],2n,a),5n,b),2n,grid,10n*grid);
  return {exactChecks,solutions:Object.fromEntries(solutions)};
}
const cap=Number(process.argv[2]||48);
console.log(classify(cap));
