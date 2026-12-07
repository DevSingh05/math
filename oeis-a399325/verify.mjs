// An exact integer certificate for inverse branching at exponent 1/4.
// The iteration only constructs weights. The final pass proves the inequalities.
const modulus = 7 ** 5;
const liftModulus = 7 * modulus;
const cutoff = 42;
const scale = 4096;
const peak = 65536;
const types = Array.from({length: modulus}, (_, t) => t)
  .filter(t => [1, 2, 4].includes(t % 7));

function fourthRootWeight(a) {
  let lo = 0, hi = 2 * scale;
  const target = 7n * BigInt(scale) ** 4n;
  while (hi - lo > 1) {
    const mid = (hi + lo) >> 1;
    if ((BigInt(mid) ** 4n << BigInt(a)) <= target) lo = mid;
    else hi = mid;
  }
  return lo;
}

const coefficient = Array.from({length: cutoff + 1}, (_, a) => fourthRootWeight(a));
function apply(weights) {
  const next = new Float64Array(modulus);
  for (const t of types) {
    let least = Infinity;
    for (let lift = t; lift < liftModulus; lift += modulus) {
      let residue = lift, sum = 0;
      for (let a = 1; a <= cutoff; a++) {
        residue = (2 * residue) % liftModulus;
        if (residue % 7 === 1) sum += coefficient[a] * weights[(residue - 1) / 7];
      }
      least = Math.min(least, sum);
    }
    next[t] = least;
  }
  return next;
}

const weights = new Int32Array(modulus);
for (const t of types) weights[t] = peak;
for (let round = 0; round < 20; round++) {
  const next = apply(weights);
  const largest = Math.max(...next);
  if (largest <= 0) throw Error('No positive normalization');
  for (const t of types)
    weights[t] = Number(BigInt(next[t]) * BigInt(peak) / BigInt(largest));
}

// Each sum is an integer < 42*8192*65536 < 2^53, so binary64 stores it exactly.
// Non-active types have weight zero. Every parent lift is included in the minimum.
const checked = apply(weights);
let minWeight = peak, minSlack = Infinity;
for (const t of types) {
  minWeight = Math.min(minWeight, weights[t]);
  minSlack = Math.min(minSlack, checked[t] - scale * weights[t]);
}
if (minWeight <= 0 || minSlack < 0) throw Error('Weight inequality failed');
console.log({types: types.length, lifts: 7*types.length, minWeight, rootWeight: weights[9], minSlack});
