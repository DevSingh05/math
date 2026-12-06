// Prove the asserted exclusions by exact residue tests on all significand intervals.
function powersTo(base, limit) {
  const powers = [1n];
  while (powers.at(-1) < limit) powers.push(powers.at(-1)*base);
  return powers;
}

function inverse(a, modulus) {
  let u = a, v = modulus, x = 1n, y = 0n;
  while (v) {
    const quotient = u/v;
    [u,v] = [v,u%v];
    [x,y] = [y,x-quotient*y];
  }
  if (u !== 1n) throw Error('A modular denominator is not a unit');
  return (x%modulus + modulus)%modulus;
}

function windowTable(p, q, h, modulusBase) {
  const limit = 10n**BigInt(h), modulus = modulusBase**BigInt(h);
  const P = powersTo(p,limit), Q = powersTo(q,limit);
  const events = [];
  for (let i=0; i<P.length-1; i++) {
    for (let j=0; j<Q.length-1; j++) {
      const divisor = P[i]*Q[j];
      if (divisor >= limit) break;
      const decade = 10n**BigInt(divisor.toString().length-1);
      events.push({i,j,point:divisor*(limit/decade), weight:decade*inverse(divisor,modulus)%modulus});
    }
  }
  events.sort((a,b) => a.point<b.point ? -1 : a.point>b.point ? 1 : 0);
  return {events,modulus,limit,P,Q};
}

function hasZeroWindow(table, multiplicity) {
  let total = 0n;
  const drops = new Map();
  for (const {i,j,point,weight} of table.events) {
    const v = BigInt(multiplicity(i,j))*weight;
    if (v === 0n) continue;
    total += 10n*v;
    drops.set(point,(drops.get(point)||0n)+9n*v);
  }
  // The map preserves sorted order. Apply coincident switches together.
  for (const drop of drops.values()) {
    total -= drop;
    if (total%table.modulus === 0n) return true;
  }
  return false;
}

function checkFinite(factors) {
  let divisors = [1n];
  for (const [p,e] of factors) {
    const previous = divisors;
    divisors = [];
    for (let k=0, power=1n; k<=e; k++,power*=p)
      for (const d of previous) divisors.push(power*d);
  }
  const n = divisors.at(-1), H = 10n**BigInt(n.toString().length);
  let sum = 0n;
  for (const d of divisors) sum += d*(H/10n**BigInt(d.toString().length));
  if (sum%H === 0n) throw Error('Integral example '+n);
}

function checkPair(p,q,h) {
  const unitBase = p===2n ? 5n : (p===5n || q===5n) ? 2n : 10n;
  const table = windowTable(p,q,h,unitBase);
  const A = table.P.length-1, B = table.Q.length-1;
  let finite=0, unbounded=0;
  for (let a=1; a<=A; a++) for (let b=1; b<=B; b++) {
    if (a<A && b<B) {
      finite++;
      checkFinite([[p,a],[q,b]]);
    } else {
      unbounded++;
      if (hasZeroWindow(table,(i,j) => Number(i<=a && j<=b))) return null;
    }
  }
  return {finite,unbounded};
}

// Coefficient of x^s in (1+...+x^a)(1+...+x^b).
function diagonal(s,a,b) {
  return Math.max(0,Math.min(s,a)-Math.max(0,s-b)+1);
}

function checkMixed(p,h) {
  const two = windowTable(5n,p,h,2n), five = windowTable(2n,p,h,5n);
  const K = five.P.length-1, E = five.Q.length-1;
  let finite=0, unbounded=0;
  const unresolved = [];
  for (let a=1; a<=K; a++) for (let b=1; b<=K; b++) for (let c=1; c<=E; c++) {
    const capped = a===K || b===K || c===E;
    if (capped) unbounded++; else finite++;
    const mult = (s,i) => i<=c ? diagonal(s,a,b) : 0;
    const oddPart = five.Q[c];
    if (5n**BigInt(b)*oddPart >= two.limit && !hasZeroWindow(two,mult)) continue;
    if (2n**BigInt(a)*oddPart >= five.limit && !hasZeroWindow(five,mult)) continue;
    if (capped) unresolved.push([a,b,c]);
    else checkFinite([[2n,a],[5n,b],[p,c]]);
  }
  return {finite,unbounded,unresolved};
}

let pairs=0, finite=0, unbounded=0;
for (const p of [2,3,5]) for (let q=p+1; q<100; q++) {
  if ((p===2 && q===5) || (p===3 && q!==5 && q!==7)) continue;
  let composite=false;
  for (let d=2; d*d<=q; d++) if (q%d===0) composite=true;
  if (composite) continue;
  let result=null;
  for (const h of [8,12,16,24]) {
    result = checkPair(BigInt(p),BigInt(q),h);
    if (result) break;
  }
  if (!result) throw Error('Unresolved pair '+p+','+q);
  pairs++; finite+=result.finite; unbounded+=result.unbounded;
}
console.log({pairs,finite,unbounded});

for (const [p,h] of [[3n,16],[7n,8]]) {
  const result=checkMixed(p,h);
  console.log('Mixed family',String(p),result);
  if (p===7n && result.unresolved.length===0) continue;
  if (p!==3n || JSON.stringify(result.unresolved)!=='[[1,54,6]]') throw Error('Unexpected tail');
  // a=1, b>=54, c=6. At precision 17 the multiplicities are constant on this tail.
  const table=windowTable(5n,3n,17,2n);
  if (5n**54n < table.limit || table.P.length-1>54) throw Error('Unstable tail');
  if (hasZeroWindow(table,(s,i) => i<=6 ? diagonal(s,1,54) : 0)) throw Error('Tail survives');
  console.log('Last tail excluded at precision 17.');
}
