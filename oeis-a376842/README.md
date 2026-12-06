# Ripà's phase shift conjecture for integer tetration (an independent proof; not the first)

> **Priority.** This conjecture was proved before us. On 30 November 2026 the GitHub user
> NOELOO6 posted a written classification
> ([comment](https://github.com/lefttosolve2/open-math-agents/pull/137883#issuecomment-7269227257))
> and a complete Lean 4 proof
> ([file](https://github.com/NOELOO6/open-math-agents/blob/06a1ba2cdd93ee310b89f836a83a78b92a7d6b49/proofs/oeis-a376842.lean),
> 1734 lines, kernel-checked by its author) in the Left to Solve project. We found that only
> on 6 December 2026, after writing this note; our first version wrongly said no proof
> existed. What follows is an independent written proof, kept as a readable account. It
> adds nothing to the status of the conjecture.

A proof of the conjecture in [OEIS A376842](https://oeis.org/A376842) (Marco Ripà, 2024;
Appendix of [arXiv:2411.00015](https://arxiv.org/abs/2411.00015)), which is also the
[Left to Solve](https://lefttosolve.com/p/oeis-a376842) problem `oeis-a376842`.

**Setup.** Fix an integer n ≥ 2 that is not a multiple of 10, and build the power tower
T_0 = 1, T_1 = n, T_2 = n^n, T_3 = n^(n^n), … It is classical that the last digits of T_k
freeze as k grows: T_k and T_{k+1} agree in their last s_k digits, and s_k increases. The
number of new frozen digits gained at height k, s_k − s_{k−1}, is the *congruence speed*; it
is eventually constant.

Look at the first digit that has **not** frozen yet: the lowest digit in which T_k and
T_{k+1} differ. Let p_k be the difference of these two digits (T_k minus T_{k+1}) modulo 10.
Starting from the first height b at which the congruence speed has become constant, the
digits p_b, p_{b+1}, p_{b+2}, p_{b+3} repeat with period 1, 2 or 4. Writing one period as a
number (for example 46 for 4, 6, 4, 6, …) gives the *asymptotic phase shift* a(n).

**Conjecture (Ripà).** a(n) always lies in the 21-element set

    {2, 4, 5, 6, 8, 9, 19, 28, 46, 64, 82,
     2486, 2684, 3971, 4268, 4862, 6248, 6842, 7931, 8426, 8624}.

(The entry notes that a priori 33 values are possible.)

**Answer: true.**

> **Theorem.** For every n ≥ 2 not divisible by 10, the congruence speed is eventually
> constant, and the phase shift a(n) is in the set above. More precisely:
>
> - if n ends in 5, a(n) = 5;
> - if n = 1 + 10^c·k with c ≥ 2 and gcd(k, 10) = 1, then a(n) is 9, 3971, 7931 or 19
>   according as k ends in 1, 3, 7 or 9;
> - otherwise a(n) is 5, or its digits are even and each is a fixed multiple ρ of the
>   previous one modulo 5, which gives exactly the remaining 16 values.

All 21 values occur for n < 20000.

## Idea

Write Δ_k = T_{k+1} − T_k. Everything is governed by one identity,

    Δ_{k+1} = T_{k+1} · (n^{Δ_k} − 1),

and by the "lifting the exponent" rules for the powers of 2 and of 5 dividing n^E − 1. They
show that the exponents of 2 and of 5 in Δ_k each grow along a straight line (or
explosively, when 2 or 5 divides n). The number of frozen digits is the smaller of the two.
Once the speed is constant one of the two is strictly smaller for good:

- if the power of 2 is the smaller one, the first unfrozen digit difference is always 5;
- if the power of 5 is the smaller one, that digit is even, and the same rules show it is
  multiplied by a fixed number modulo 5 at each step, so it cycles through 1, 2 or 4 even
  digits;
- the two can stay equal for ever only for n = 1 + 10^c·k, which is handled directly.

## Conventions

- Precise definitions are those of the Left to Solve statement, restated in Section 0
  below: s_k = min(v_2(Δ_k), v_5(Δ_k)), and p_k = −(Δ_k / 10^{s_k}) mod 10.
- **Height 1.** The speed at height 1 is taken to be s_1, the whole number of stable digits
  of n versus n^n (the convention of OEIS A371074 and of the Left to Solve statement). This
  matters only for the bases n = 1 + 10^c·k: with a different height-1 convention the cycle
  would be read one step earlier (for example 1, 3, 9, 7 instead of 3, 9, 7, 1 for n = 301),
  which is not in the list. Ripà's paper itself gives 3, 9, 7, 1 for 301 and 1, 9 for 901,
  in agreement with the convention used here.
- **One listed term.** With these definitions a(21) = 2486 (speeds 2, 1, 1, … so b = 2, and
  digits 6, 2, 4, 8, … from height 1). The OEIS data list 6248, the same cycle read from
  height 1. Both are in the set, so the theorem is not affected; we have not reported this
  to the OEIS.

## 0. Statement

All quantities are natural numbers.

- T_0 = 1, T_{k+1} = n^{T_k}; Δ_k = T_{k+1} − T_k.
- s_k = min(v_2(Δ_k), v_5(Δ_k)) (`stableDigits`).
- speed(1) = s_1, and speed(k) = s_k − s_{k−1} for k ≥ 2.
- b is the least b ≥ 1 such that speed(k) = speed(b) for all k ≥ b (`FirstStable`).
- p_k = (10 − (Δ_k / 10^{s_k}) mod 10) mod 10 (`phaseDigit`).
- compress(s1, s2, s3, s4) = s1 if s1 = s2 = s3 = s4; the two-digit number s1 s2 if
  s1 = s3 and s2 = s4; the four-digit number s1 s2 s3 s4 otherwise.

**Theorem.** For every n ≥ 2 with 10 ∤ n, b exists and
compress(p_b, p_{b+1}, p_{b+2}, p_{b+3}) is in the set.

## 1. Notation and the truncated subtractions

Fix n ≥ 2, 10 ∤ n. Write

- T_k = tet n k, so T_0 = 1, T_1 = n, T_{k+1} = n^{T_k};
- Δ_k = T_{k+1} − T_k (k ≥ 0);
- a_k = v_2(Δ_k), c_k = v_5(Δ_k), s_k = min(a_k, c_k) = stableDigits n k;
- p_k = phaseDigit n k.

**(T1) `tet n (k+1) - tet n k` is a true difference and is positive.** Since n ≥ 2 and T_k ≥ 1, T_{k+1} = n^{T_k} > T_k (as n^x > x for all x ≥ 1 when n ≥ 2). So Δ_k ≥ 1 and the ℕ-subtraction is not truncated. In particular the valuations a_k, c_k are those of a positive integer.

**(T2) `speed`.** For k ≥ 2, `speed n k` equals the true difference s_k − s_{k−1} provided s_k ≥ s_{k−1}. In each case below we prove that s_k is nondecreasing for k ≥ 1 (statements M-I, M-II, M-III). Only k ≥ 1 matters, because `StableFrom` only involves heights ≥ b ≥ 1 and `speed n 1` does not involve s_0.

**(T3) `diff / 10^s`.** 10^{s_k} divides Δ_k by definition of s_k, so the floor division is exact.

Useful growth facts (n ≥ 2):

- (Gr1) T_{k+1} ≥ n·T_k, because n^x ≥ n·x for x ≥ 1 (n^{x−1} ≥ 2^{x−1} ≥ x). Hence T_{k+1} − T_k ≥ (n−1)T_k ≥ n − 1.
- (Gr2) T_k ≥ n·2^{k−1} for k ≥ 1 (from T_1 = n and T_{k+1} ≥ 2T_k).

## 2. Lemmas

### Lemma R (recurrence)
For k ≥ 0: Δ_{k+1} = T_{k+1}·(n^{Δ_k} − 1).

*Proof.* Δ_{k+1} = n^{T_{k+1}} − n^{T_k} = n^{T_k}(n^{T_{k+1}−T_k} − 1) = T_{k+1}(n^{Δ_k} − 1), using T_{k+1} = n^{T_k}. ∎

### Lemma L2
Let n be odd and E > 0 even. Then v_2(n^E − 1) = v_2(n² − 1) + v_2(E) − 1.

*Proof.* Write E = 2^r·m with r ≥ 1 and m odd. Repeatedly using x² − 1 = (x−1)(x+1),

n^E − 1 = (n^{2m} − 1) · ∏_{i=1}^{r−1} (n^{2^i m} + 1).

For i ≥ 1, n^{2^i m} is the square of an odd number, so it is ≡ 1 (mod 8) and n^{2^i m} + 1 ≡ 2 (mod 8) has 2-adic valuation exactly 1. There are r − 1 such factors. Next, n^{2m} − 1 = (n² − 1)(1 + n² + n⁴ + … + n^{2(m−1)}), and the second factor is a sum of m odd numbers with m odd, hence odd. Therefore v_2(n^E − 1) = v_2(n²−1) + (r − 1). ∎

### Lemma L5
Let 5 ∤ n, let t ∈ {1, 2, 4} be the multiplicative order of n modulo 5, and write n^t = 1 + 5^g·m with g ≥ 1 and 5 ∤ m. Let E ≥ 1.

(a) If t ∤ E then v_5(n^E − 1) = 0.

(b) If E = t·F, with F = 5^r·F', 5 ∤ F', then n^E − 1 = 5^{g+r}·w with w ≡ m·F' (mod 5). In particular v_5(n^E − 1) = g + v_5(F) = g + v_5(E) (as 5 ∤ t), and the 5-free part of n^E − 1 is ≡ m·F' (mod 5).

*Proof.* (a) n^E ≡ 1 (mod 5) iff t | E.

(b) Step 1: for h ≥ 1 and any integer μ, (1 + 5^h μ)^5 = 1 + 5^{h+1} μ' with μ' ≡ μ (mod 5). Indeed
(1 + 5^h μ)^5 − 1 = 5·5^h μ + 10·5^{2h} μ² + 10·5^{3h} μ³ + 5·5^{4h} μ⁴ + 5^{5h} μ⁵,
and dividing by 5^{h+1} gives μ + 2·5^h μ² + 2·5^{2h} μ³ + 5^{3h} μ⁴ + 5^{4h−1} μ⁵, where every term after the first is divisible by 5 because h ≥ 1.

Applying Step 1 r times starting from n^t = 1 + 5^g m: n^{t·5^r} = 1 + 5^{g+r} m_r with m_r ≡ m (mod 5).

Step 2: with h = g + r ≥ 1, (1 + 5^h m_r)^{F'} − 1 = Σ_{i≥1} C(F', i) 5^{hi} m_r^i = 5^h·(F' m_r + 5^h·(integer)). So w ≡ F'·m_r ≡ F'·m (mod 5), and 5 ∤ w since 5 ∤ F' m. ∎

### Lemma U (5-adic step)
Assume 5 ∤ n (so 5 ∤ T_k for all k). Let U_k := (Δ_k / 5^{c_k}) mod 5, a unit mod 5. With t, g, m as in L5:

- if t ∤ Δ_k then c_{k+1} = 0;
- if t | Δ_k then c_{k+1} = c_k + g and U_{k+1} ≡ T_{k+1}·m·t^{−1}·U_k (mod 5).

*Proof.* By Lemma R, Δ_{k+1} = T_{k+1}(n^{Δ_k} − 1) with 5 ∤ T_{k+1}. If t ∤ Δ_k use L5(a). If t | Δ_k, put F = Δ_k/t; since 5 ∤ t, v_5(F) = c_k and F' = F/5^{c_k} satisfies t·F' = Δ_k/5^{c_k}, i.e. F' ≡ t^{−1} U_k (mod 5). L5(b) gives n^{Δ_k} − 1 = 5^{g + c_k} w with w ≡ m t^{−1} U_k. Multiply by T_{k+1}. ∎

### Lemma D (digit regimes)
Let Q_k = Δ_k / 10^{s_k} (an exact quotient, T3), so p_k = (10 − Q_k % 10) % 10.

(i) If a_k < c_k: s_k = a_k, Q_k = (Δ_k/2^{a_k})/5^{a_k} is odd and divisible by 5 (because c_k − a_k ≥ 1), so Q_k ≡ 5 (mod 10) and **p_k = 5**.

(ii) If c_k < a_k: s_k = c_k, Q_k = (Δ_k/5^{c_k})/2^{c_k} is even (because a_k − c_k ≥ 1) and not divisible by 5. From Q_k·2^{c_k} = Δ_k/5^{c_k} ≡ U_k we get Q_k ≡ U_k·2^{−c_k} (mod 5). Q_k % 10 is then one of 2, 4, 6, 8, so p_k = 10 − Q_k % 10 ∈ {2, 4, 6, 8} and **p_k ≡ −U_k·2^{−c_k} (mod 5)**. Since reduction mod 5 is a bijection {2,4,6,8} → {2,4,1,3}, p_k is the unique even digit in that residue class.

(iii) If a_k = c_k: Q_k is coprime to 10, so Q_k % 10 ∈ {1,3,7,9} and p_k ∈ {9,7,3,1}: an odd digit different from 5. (This regime is only used in Case III(A), where p_k is computed directly; in all other cases we prove it does not occur at heights ≥ b.)

### Lemma G (geometric even digits land in the set)
Let d_0, d_1, d_2, d_3 ∈ {2,4,6,8} with d_{i+1} ≡ ρ·d_i (mod 5) for i = 0,1,2, where ρ ∈ {1,2,3,4}. Then compressDigits d_0 d_1 d_2 d_3 ∈ conjecturedSet.

*Proof.* The d_i are determined by d_0 and ρ (unique even digit in each nonzero class mod 5).

- ρ = 1: all equal, s1 = s3, s2 = s4, s1 = s2, result d_0 ∈ {2,4,6,8}. All four are in the set.
- ρ = 4: (d_0, d_1, d_2, d_3) = (d, 10−d, d, 10−d), and d ≠ 10 − d. Result 10d + (10−d): 28, 46, 64, 82 for d = 2, 4, 6, 8. All in the set.
- ρ = 2: d_2 ≡ 4d_0 ≡ −d_0, so d_2 = 10 − d_0 ≠ d_0 and the result is the 4-digit number. d_0 = 2: 2,4,8,6 → 2486. d_0 = 4: 4,8,6,2 → 4862. d_0 = 6: 6,2,4,8 → 6248. d_0 = 8: 8,6,2,4 → 8624. All in the set.
- ρ = 3: again d_2 = 10 − d_0. d_0 = 2: 2,6,8,4 → 2684. d_0 = 4: 4,2,6,8 → 4268. d_0 = 6: 6,8,4,2 → 6842. d_0 = 8: 8,4,2,6 → 8426. All in the set. ∎

Also compressDigits 5 5 5 5 = 5 ∈ conjecturedSet.

### Lemma B (existence of b)
If there is some K ≥ 1 with `speed n k` constant for all k ≥ K, then `StableFrom n K` holds, the set {h : StableFrom n h} is a nonempty set of naturals, and its least element b satisfies `FirstStable n b`. ∎

So in each case it suffices to (1) show the speed is eventually constant and (2) show that at every height k ≥ b the digit regime is the one claimed. For (2) we never need the exact value of b, only an inequality "b > k₁" proved by showing `StableFrom n h` fails for all h ≤ k₁. (The exact b is also recorded where it is cheap; the theorem does not depend on it.)

The cases: **I** n ≡ 5 (mod 10); **II** n even, 5 ∤ n; **III** n odd, 5 ∤ n. These exhaust n with 10 ∤ n.

## 3. Case I: n ≡ 5 (mod 10)

Here n ≥ 5 is odd. Let e = v_5(n) ≥ 1, a_0 = v_2(n − 1) ≥ 1, s = v_2(n² − 1) − 1.

**I.1 (2-adic).** All T_k are odd, so every Δ_k is even and positive. By Lemma R and L2, a_{k+1} = v_2(T_{k+1}) + v_2(n^{Δ_k} − 1) = 0 + v_2(n²−1) + a_k − 1 = a_k + s. Hence **a_k = a_0 + k·s for all k ≥ 0**.

**I.2 (size of s).** v_2(n²−1) = v_2(n−1) + v_2(n+1); one of n−1, n+1 is ≡ 2 (mod 4), so s equals the valuation of the other one. Thus s ≥ 2 and 2^s ≤ n + 1, i.e. s ≤ log_2(n+1). Also 2^{n−1} > n + 1 for n ≥ 5 (16 > 6, and the left side doubles). So **2 ≤ s < n − 1**.

**I.3 (5-adic).** For k ≥ 1, v_5(T_k) = e·T_{k−1} and v_5(T_{k+1}) = e·T_k > e·T_{k−1}, so **c_k = e·T_{k−1} for k ≥ 1** (c_1 = e, c_2 = e·n, c_3 = e·n^n, …). (c_0 = v_5(n−1) = 0 is not used.)

**M-I.** a_k is increasing and c_k (k ≥ 1) is increasing, so s_k = min(a_k, c_k) is nondecreasing for k ≥ 1.

**I.4.** Put D_k = c_k − a_k for k ≥ 1. Then D_{k+1} − D_k = e(T_k − T_{k−1}) − s ≥ (n − 1) − s > 0 by (Gr1) and I.2. So D_k is strictly increasing in k ≥ 1, and D_k → ∞. Let k₀ ≥ 1 be the least k with D_k > 0. Then D_k > 0 (a_k < c_k) for all k ≥ k₀, and D_k ≤ 0 for 1 ≤ k < k₀.

**I.5 (speeds).** For k ≥ k₀ + 1 both k and k − 1 are ≥ k₀, so speed(k) = a_k − a_{k−1} = s. So the speed is eventually constant and b exists (Lemma B), with b ≤ k₀ + 1.

**I.6 (b ≥ k₀).** If k₀ = 1 nothing to prove. Let k₀ ≥ 2 and k₁ = k₀ − 1 ≥ 1, so D_{k₁} ≤ 0 and s_{k₁} = c_{k₁}. Suppose `StableFrom n h` for some h ≤ k₁. Then speed(k₁) = speed(k₁+1) = speed(k₁+2) = s (the last by I.5).
- speed(k₁+1) = a_{k₁+1} − c_{k₁} = s + a_{k₁} − c_{k₁} = s − D_{k₁}. So D_{k₁} = 0.
- If k₁ = 1: speed(1) = s_1 = c_1 = a_1 = a_0 + s > s. Contradiction.
- If k₁ ≥ 2: D_{k₁−1} < D_{k₁} = 0, so s_{k₁−1} = c_{k₁−1} and speed(k₁) = c_{k₁} − c_{k₁−1} = e(T_{k₁−1} − T_{k₁−2}) ≥ n − 1 > s. Contradiction.

So b ≥ k₀ (and b ∈ {k₀, k₀+1}).

**I.7 (conclusion).** For k ≥ b we have a_k < c_k, so p_k = 5 by Lemma D(i). The four digits are 5,5,5,5 and compressDigits gives 5. ∎ (Case I)

## 4. Case II: n even, 5 ∤ n

Let ν = v_2(n) ≥ 1; t, g, m as in L5. Since n is even and 5 ∤ n: n ≡ 6 (mod 10) gives t = 1; n ≡ 4 (mod 10) gives t = 2; n ≡ 2, 8 (mod 10) gives t = 4.

**II.1 (2-adic).** Δ_0 = n − 1 is odd: a_0 = 0. For k ≥ 1, v_2(T_k) = ν·T_{k−1} < ν·T_k = v_2(T_{k+1}), so **a_k = ν·T_{k−1} for k ≥ 1**: a_1 = ν, a_2 = ν·n, a_3 = ν·n^n, …. By (Gr2), a_k ≥ T_{k−1} ≥ n·2^{k−2} for k ≥ 2.

**II.2 (when does t divide Δ_k).** t = 1: always. t = 2: Δ_0 is odd (no); Δ_k is even for k ≥ 1 (yes). t = 4: Δ_0 no; Δ_1 iff a_1 = ν ≥ 2, i.e. iff 4 | n; Δ_k for k ≥ 2 yes, since a_k ≥ n·2^{k−2} ≥ 2.

**II.3 (c_k, every small k written out, using Lemma U).**

- c_0 = v_5(n − 1): equals g if t = 1 (then n^t − 1 = n − 1), and 0 if t ∈ {2, 4} (then n ≢ 1 mod 5).
- **t = 1 (n ≡ 6 mod 10):** t | Δ_k always, so c_{k+1} = c_k + g for all k ≥ 0: **c_k = g(k + 1), k ≥ 0.**
- **t = 2 (n ≡ 4 mod 10):** t ∤ Δ_0 so c_1 = 0; t | Δ_k for k ≥ 1 so c_{k+1} = c_k + g: **c_1 = 0, c_k = g(k − 1) for k ≥ 1.**
- **t = 4 and 4 | n:** t ∤ Δ_0 so c_1 = 0; t | Δ_1 so c_2 = g; t | Δ_k for k ≥ 2: **c_k = g(k − 1) for k ≥ 1.**
- **t = 4 and n ≡ 2 (mod 4):** t ∤ Δ_0 so c_1 = 0; t ∤ Δ_1 so c_2 = 0; t | Δ_k for k ≥ 2 so c_3 = g, c_4 = 2g, …: **c_1 = c_2 = 0, c_k = g(k − 2) for k ≥ 2.**

In all sub-cases c_{k+1} = c_k + g for every k ≥ 2.

**II.4 (unit recurrence for k ≥ 2).** For k ≥ 2, T_k = n^{T_{k−1}} with T_{k−1} ≥ n ≥ 2 and n even, so 4 | T_k and T_{k+1} = n^{T_k} ≡ 1 (mod 5) (Fermat). Also t | Δ_k (II.2). Lemma U gives **U_{k+1} ≡ m·t^{−1}·U_k (mod 5) for all k ≥ 2.**

**II.5 (size bounds).** 5^g divides n^t − 1, so 5^g ≤ n^t − 1 < n^4. Also n^4 ≤ 5^n for all n ≥ 2 (16 ≤ 25, 81 ≤ 125, and for n ≥ 3, (n+1)^4 ≤ (4/3)^4 n^4 < 5·n^4 ≤ 5^{n+1}). Hence 5^g < 5^n, i.e. **g ≤ n − 1**. For t = 1 more is true: 5^g ≤ n − 1, hence n ≥ 5^g + 1 > 3g, i.e. **3g < n**.

**II.6 (c_k < a_k).**
- Sub-cases with t ∈ {2, 4}: for k = 1, c_1 = 0 < ν = a_1. For k ≥ 2, c_k ≤ g(k − 1) ≤ (n − 1)(k − 1) < n·2^{k−2} ≤ a_k, using k − 1 ≤ 2^{k−2} for k ≥ 2. So **c_k < a_k for all k ≥ 1.**
- Sub-case t = 1: for k ≥ 2, c_k = g(k + 1) ≤ 3g·2^{k−2} < n·2^{k−2} ≤ a_k, using k + 1 ≤ 3·2^{k−2} for k ≥ 2 (3 ≤ 3, 4 ≤ 6, then the right side doubles) and 3g < n. So **c_k < a_k for all k ≥ 2.** At k = 1: a_1 = ν and c_1 = 2g, no inequality is claimed.

**M-II.** For k ≥ 1, a_k is increasing and c_k is nondecreasing, so s_k is nondecreasing for k ≥ 1.

**II.7 (speeds and b).**
- *t = 2, or t = 4 with 4 | n.* s_k = c_k = g(k − 1) for k ≥ 1. speed(1) = s_1 = 0; speed(k) = g for k ≥ 2. `StableFrom n 2` holds, `StableFrom n 1` fails (0 ≠ g). **b = 2.**
- *t = 4, n ≡ 2 (mod 4).* s_1 = s_2 = 0, s_k = g(k − 2) for k ≥ 2. speed(1) = 0, speed(2) = 0, speed(k) = g for k ≥ 3. `StableFrom n 3` holds; h = 1, 2 fail (0 ≠ g = speed(3)). **b = 3.**
- *t = 1.* s_1 = min(ν, 2g); s_k = g(k + 1) for k ≥ 2. speed(k) = g for k ≥ 3; speed(2) = 3g − min(ν, 2g) ≥ g with equality iff ν ≥ 2g; speed(1) = min(ν, 2g).
  - If ν < 2g: speed(2) > g = speed(3), so h = 1, 2 fail; **b = 3.**
  - If ν ≥ 2g: speed(2) = g, and speed(1) = 2g ≠ g, so h = 1 fails; **b = 2.**

In every sub-case **b ≥ 2**, b exists, and for all k ≥ b: c_k < a_k (II.6).

**II.8 (conclusion).** For k ≥ b ≥ 2, Lemma D(ii) gives p_k ∈ {2,4,6,8} and p_k ≡ −U_k·2^{−c_k} (mod 5). By II.3 and II.4 (valid for k ≥ 2), p_{k+1} ≡ −U_{k+1}·2^{−c_k−g} ≡ (m·t^{−1}·2^{−g})·p_k (mod 5). With ρ = m·t^{−1}·2^{−g} mod 5 ∈ {1,2,3,4}, Lemma G applies to (p_b, p_{b+1}, p_{b+2}, p_{b+3}). ∎ (Case II)

## 5. Case III: n odd, 5 ∤ n. Common facts

Let a_0 = v_2(n − 1) ≥ 1, s = v_2(n² − 1) − 1, and t, g, m as in L5.

**III.1 (2-adic).** Exactly as in I.1 (T_k odd, Δ_k even, Lemma R and L2): **a_k = a_0 + k·s for all k ≥ 0.** As in I.2, s ≥ 2. More precisely: if n ≡ 1 (mod 4) then v_2(n+1) = 1 and s = a_0 ≥ 2; if n ≡ 3 (mod 4) then a_0 = 1 and s = v_2(n+1) ≥ 2. In particular a_k ≥ 3 for all k ≥ 1.

**III.2 (when does t divide Δ_k).** For k ≥ 1, a_k ≥ 3 so 4 | Δ_k and t | Δ_k. For k = 0 (Δ_0 = n − 1): t = 1 yes; t = 2 yes (n − 1 even); t = 4 iff n ≡ 1 (mod 4).

**III.3 (c_k, small k written out).** c_0 = v_5(n−1) is g if t = 1 and 0 otherwise.
- **t = 1 (n ≡ 1 mod 5):** c_{k+1} = c_k + g for all k ≥ 0, so c_k = g(k+1). Set j = −1.
- **t = 2 (n ≡ 4 mod 5):** c_0 = 0, c_1 = 0 + g, then +g each step: c_k = g·k. Set j = 0.
- **t = 4, n ≡ 1 (mod 4):** c_0 = 0, t | Δ_0 so c_1 = g, then +g: c_k = g·k. Set j = 0.
- **t = 4, n ≡ 3 (mod 4):** c_0 = 0, t ∤ Δ_0 so c_1 = 0, then c_2 = g, c_3 = 2g, …: c_k = g(k − 1) for k ≥ 1. Set j = 1.

So **c_k = g(k − j) for all k ≥ 1**, j ∈ {−1, 0, 1}, and c_{k+1} = c_k + g for all k ≥ 1.

**III.4 (unit recurrence for k ≥ 1).** For k ≥ 1, T_k = n^{T_{k−1}} with T_{k−1} odd, and n² ≡ 1 (mod 8), so T_k ≡ n (mod 4). Hence T_{k+1} = n^{T_k} ≡ n^n (mod 5) (exponent mod 4, Fermat). With III.2 and Lemma U: **U_{k+1} ≡ n^n·m·t^{−1}·U_k (mod 5) for all k ≥ 1.**

**M-III.** a_k and c_k (k ≥ 1) are nondecreasing, so s_k is nondecreasing for k ≥ 1.

Define D(k) = c_k − a_k = (g − s)·k − g·j − a_0 for k ≥ 1.

**III.5 (when D ≡ 0).** D(k) = 0 for all k ≥ 1 iff g = s and g·j = −a_0. As a_0 ≥ 1 this forces j = −1 and a_0 = g = s. j = −1 means n ≡ 1 (mod 5) and g = v_5(n−1). If n ≡ 3 (mod 4) then a_0 = 1 while s ≥ 2, impossible; so n ≡ 1 (mod 4) and a_0 = s ≥ 2. Thus D ≡ 0 iff v_2(n − 1) = v_5(n − 1) = c for some c ≥ 2, i.e. iff
**n = 1 + 10^c·k' with c ≥ 2 and gcd(k', 10) = 1.** This is sub-case (A). All other n are sub-case (B).

## 6. Case III(A): n = 1 + 10^c·k', c ≥ 2, gcd(k', 10) = 1

This sub-case is proved directly, without Lemma U.

**A.1 Claim.** For all k ≥ 0: Δ_k ≡ 10^{c(k+1)}·k'^{k+1} (mod 10^{c(k+1)+1}).

*Proof by induction.* k = 0: Δ_0 = n − 1 = 10^c k'. Step: assume the claim for k, so Δ := Δ_k = 10^{c(k+1)}(k'^{k+1} + 10q) and v_2(Δ) = v_5(Δ) = c(k+1) =: V. Expand

n^Δ − 1 = Σ_{i ≥ 1} C(Δ, i)·(10^c k')^i.

For i ≥ 2 and p ∈ {2, 5}: from i·C(Δ,i) = Δ·C(Δ−1, i−1) we get v_p(C(Δ,i)) ≥ V − v_p(i). So the i-th term has v_p ≥ V − v_p(i) + c·i. Now v_p(i) ≤ log_2 i ≤ i − 1 and c ≥ 2 give c(i − 1) ≥ 2(i − 1) ≥ (i − 1) + 1 ≥ v_p(i) + 1, hence v_p(term) ≥ V + c + 1. So all terms with i ≥ 2 are divisible by 10^{V+c+1}, and

n^Δ − 1 ≡ Δ·10^c·k' ≡ 10^{V+c}·k'^{k+2} (mod 10^{V+c+1}).

Finally T_{k+1} is a power of n ≡ 1 (mod 10), so T_{k+1} ≡ 1 (mod 10) and Δ_{k+1} = T_{k+1}(n^Δ − 1) ≡ 10^{c(k+2)} k'^{k+2} (mod 10^{c(k+2)+1}). ∎

(Where c ≥ 2 is used: for i = 2, p = 2 the inequality c(i−1) ≥ v_p(i) + 1 reads c ≥ 2. For c = 1 the base is not in sub-case (A) anyway: then n ≡ 3 mod 4.)

**A.2.** Since k' is coprime to 10: a_k = c_k = s_k = c(k+1) for all k ≥ 0, and Q_k ≡ k'^{k+1} (mod 10), so **p_k = (−k'^{k+1}) mod 10**.

**A.3 (b = 2).** speed(1) = s_1 = 2c; speed(k) = c for k ≥ 2. `StableFrom n 2` holds; `StableFrom n 1` fails because 2c ≠ c. So b = 2. (This is exactly where the height-1 convention matters; see "Conventions" above.)

**A.4 (digits at heights 2, 3, 4, 5):** p = −k'^3, −k'^4, −k'^5, −k'^6 mod 10.
- k' ≡ 1: 9, 9, 9, 9 → 9.
- k' ≡ 3: 27, 81, 243, 729 → −7, −1, −3, −9 → 3, 9, 7, 1 → s1 ≠ s3 → 3971.
- k' ≡ 7: 343, 2401, 16807, 117649 → −3, −1, −7, −9 → 7, 9, 3, 1 → 7931.
- k' ≡ 9: 729, 6561, …9, …1 → −9, −1, −9, −1 → 1, 9, 1, 9 → 19.

All four results are in conjecturedSet. ∎ (Case III(A))

## 7. Case III(B): n odd, 5 ∤ n, not of the form in (A)

By III.5, D(k) is an affine function of k ≥ 1 that is not identically zero.

**B-parallel: g = s.** D(k) = −g·j − a_0 is a nonzero constant. So either a_k < c_k for all k ≥ 1 or c_k < a_k for all k ≥ 1; in both cases s_k is one fixed line of slope g = s for k ≥ 1, speed(k) = s for all k ≥ 2, and b exists (b ∈ {1, 2}). The regime is the same strict regime at every k ≥ 1, in particular at every k ≥ b.

**B-crossing: g ≠ s.** Let σ = min(g, s), σ' = max(g, s). Call E the sequence (a_k or c_k) with slope σ and O the one with slope σ'. E(k) − O(k) is strictly decreasing in k and tends to −∞. Let k₁ ≥ 0 be the number of k ≥ 1 with E(k) ≥ O(k); these k are exactly 1, …, k₁. Then

- s_k = O(k) for 1 ≤ k ≤ k₁;
- s_k = E(k) < O(k) for k > k₁.

Speeds: for k ≥ k₁ + 2 (and k ≥ 2), speed(k) = E(k) − E(k−1) = σ. So b exists and b ≤ max(k₁ + 2, 2).

*Claim: b > k₁.* Nothing to prove if k₁ = 0. Let k₁ ≥ 1 and suppose `StableFrom n h` with h ≤ k₁. Then speed(k₁) = speed(k₁ + 2) = σ.
- If k₁ ≥ 2: speed(k₁) = O(k₁) − O(k₁ − 1) = σ' ≠ σ. Contradiction.
- If k₁ = 1: speed(1) = s_1 = O(1).
  - If O = (a_k) (so σ' = s, σ = g < s): O(1) = a_0 + s > s > σ. Contradiction.
  - If O = (c_k) (so σ' = g, σ = s < g): O(1) = c_1 = g(1 − j) ∈ {2g, g, 0}. But 2g > g > s and 0 < 2 ≤ s. So O(1) ≠ σ. Contradiction.

Hence for every k ≥ b we are strictly in the E-regime.

**B-conclusion.** In both B-parallel and B-crossing, b exists and one of the following holds for all k ≥ b:

- a_k < c_k: then p_k = 5 (Lemma D(i)) and the result is 5; or
- c_k < a_k: then, since b ≥ 1 and III.3, III.4 are valid for all k ≥ 1, Lemma D(ii) gives p_k ∈ {2,4,6,8} and p_{k+1} ≡ −U_{k+1} 2^{−c_k − g} ≡ (n^n·m·t^{−1}·2^{−g})·p_k (mod 5). Lemma G applies with ρ = n^n m t^{−1} 2^{−g} mod 5.

∎ (Case III(B)), and the theorem is proved.

## 8. Hand checks on small bases

The "direct" columns come from a direct computation of the towers modulo 10^200 that uses no formula from the proof. Heights k = 0..5 for a_k, c_k; speeds for k = 1..6; digits p_1..p_7.

| n | a_k direct | c_k direct | speeds | b | p_1.. | result |
|---|---|---|---|---|---|---|
| 2 | 0,1,2,4,16,big | 0,0,0,1,2,3 | 0,0,1,1,1,1 | 3 | 8,8,8,8,8,8,8 | 8 |
| 3 | 1,3,5,7,9,11 | 0,0,1,2,3,4 | 0,1,1,1,1,1 | 2 | 6,4,6,4,6,4,6 | 46 |
| 4 | 0,2,8,big | 0,0,1,2,3,4 | 0,1,1,1,1,1 | 2 | 8,6,2,4,8,6,2 | 6248 |
| 5 | 2,4,6,8,10,12 | 0,1,5,big | 1,4,3,2,2,2 | 4 | 8,8,5,5,5,5,5 | 5 |
| 6 | 0,1,6,big | 1,2,3,4,5,6 | 1,2,1,1,1,1 | 3 | 5,8,4,2,6,8,4 | 4268 |
| 7 | 1,4,7,10,13,16 | 0,0,2,4,6,8 | 0,2,2,2,2,2 | 2 | 4,2,6,8,4,2,6 | 2684 |
| 9 | 3,6,9,12,15,18 | 0,1,2,3,4,5 | 1,1,1,1,1,1 | 1 | 2,2,2,2,2,2,2 | 2 |
| 11 | 1,3,5,7,9,11 | 1,2,3,4,5,6 | 2,1,1,1,1,1 | 2 | 4,4,4,4,4,4,4 | 4 |
| 15 | 1,5,9,13,17,21 | 0,1,15,big | 1,8,4,4,4,4 | 3 | 4,5,5,5,5,5,5 | 5 |
| 21 | 2,4,6,8,10,12 | 1,2,3,4,5,6 | 2,1,1,1,1,1 | 2 | 6,2,4,8,6,2,4 | 2486 |
| 25 | 3,6,9,12,15,18 | 0,2,50,big | 2,7,3,3,3,3 | 3 | 4,5,5,5,5,5,5 | 5 |
| 101 | 2,4,6,8,10,12 | 2,4,6,8,10,12 | 4,2,2,2,2,2 | 2 | 9,9,9,9,9,9,9 | 9 |

What the proof predicts, by hand:

- **n = 2** (II, t = 4, 2^4 = 1 + 5·3: g = 1, m = 3; ν = 1; n ≡ 2 mod 4). a_k = T_{k−1}: 1, 2, 4, 16. c_1 = c_2 = 0, c_k = k − 2. b = 3. ρ = 3·4^{−1}·2^{−1} = 3·4·3 = 36 ≡ 1: constant digit. Exact check: T = 1, 2, 4, 16, 65536; Δ_3 = 65520 = 2^4·5·819, s_3 = 1, Q_3 = 6552, p_3 = 8. Matches.
- **n = 3** (III(B), t = 4, 81 = 1 + 5·16: g = 1, m ≡ 1; n ≡ 3 mod 4 so j = 1; a_0 = 1, s = v_2(8) − 1 = 2). a_k = 1 + 2k, c_k = k − 1. g ≠ s, E = c, k₁ = 0. Speeds 0, 1, 1, …; b = 2. ρ = 3^3·1·4^{−1}·2^{−1} ≡ 2·4·3 = 24 ≡ 4: digits alternate d, 10 − d. Exact: Δ_1 = 24 (p_1 = 6), Δ_2 = 3^27 − 27 = 7625597484960, s_2 = 1, Q_2 % 10 = 6, p_2 = 4. Result 46. Matches.
- **n = 4** (II, t = 2, 16 = 1 + 5·3: g = 1, m = 3; ν = 2). a_k = 2T_{k−1}: 2, 8, 512. c_k = k − 1. b = 2. ρ = 3·2^{−1}·2^{−1} = 3·3·3 = 27 ≡ 2: 6 → 2 → 4 → 8. Matches 6248.
- **n = 5** (I, e = 1, a_0 = 2, s = v_2(24) − 1 = 2). a_k = 2 + 2k; c_1 = 1, c_2 = 5, c_3 = 3125. D_1 = −3, D_2 = −1, D_3 > 0: k₀ = 3. speed(3) = a_3 − c_2 = 3 ≠ 2, so b = 4. Digits 5. Matches (and p_1 = p_2 = 8 are even, as c < a there).
- **n = 6** (II, t = 1, g = 1, m = 1, ν = 1 < 2g). c_k = k + 1; a_1 = 1, a_2 = 6. s_1 = 1, s_2 = 3, s_3 = 4: speeds 1, 2, 1, …; b = 3. ρ = 1·1·2^{−1} = 3: p_2 = 8 → 4 → 2 → 6 → 8. From b = 3: 4, 2, 6, 8 → 4268. Matches. (p_1 = 5 because a_1 < c_1.)
- **n = 7** (III(B), t = 4, 2401 = 1 + 25·96: g = 2, m ≡ 1; j = 1; a_0 = 1, s = v_2(48) − 1 = 3). a_k = 1 + 3k, c_k = 2(k − 1). E = c, k₁ = 0; speeds 0, 2, 2; b = 2. ρ = 7^7·1·4^{−1}·2^{−2} ≡ 3·4·4 = 48 ≡ 3: 2 → 6 → 8 → 4. Matches 2684.
- **n = 9** (III(B), t = 2, 81 = 1 + 5·16: g = 1, m ≡ 1; j = 0; a_0 = 3, s = v_2(80) − 1 = 3). a_k = 3 + 3k, c_k = k. E = c, k₁ = 0; s_k = k, speeds 1, 1, 1; b = 1. ρ = 9^9·1·2^{−1}·2^{−1} ≡ 4·3·3 = 36 ≡ 1. Constant 2. Matches.
- **n = 11** (III(B), t = 1, g = 1, m = 2; j = −1; a_0 = 1, s = v_2(120) − 1 = 2). a_k = 1 + 2k, c_k = k + 1. D(k) = −k < 0 for k ≥ 1. Speeds 2, 1, 1; b = 2. ρ = 11^11·2·1·2^{−1} ≡ 1. Constant 4. Matches.
- **n = 15** (I, e = 1, a_0 = 1, s = v_2(224) − 1 = 4). a_k = 1 + 4k; c_1 = 1, c_2 = 15. D_1 = −4 < 0, D_2 = 6 > 0: k₀ = 2. Speeds 1, 9 − 1 = 8, 4, 4; b = 3. Matches.
- **n = 21** (III(B), t = 1, g = 1, m = 4; j = −1; a_0 = 2, s = v_2(440) − 1 = 2). a_k = 2 + 2k, c_k = k + 1, D < 0. Speeds 2, 1, 1; b = 2. ρ = 21^21·4·1·2^{−1} ≡ 1·4·3 = 12 ≡ 2: 6 → 2 → 4 → 8. From b = 2: 2486. Matches direct computation. **The OEIS entry lists a(21) = 6248**, which is the same cycle read from height 1; see "Conventions" above.
- **n = 25** (I, e = 2, a_0 = 3, s = v_2(624) − 1 = 3). a_k = 3 + 3k; c_1 = 2, c_2 = 50. D_1 = −4, D_2 = 41: k₀ = 2. Speeds 2, 9 − 2 = 7, 3, 3; b = 3. Matches.
- **n = 101** (III(A), c = 2, k' = 1). a_k = c_k = 2(k + 1); speeds 4, 2, 2; b = 2; p_k = −1 ≡ 9. Matches.

## Check

- `check.py` (written by the referee, independent of the proof): computes the towers modulo
  a large power of 10 straight from the definitions, finds b and the four digits, and tests
  membership. `python3 check.py 2 20000` takes about a minute: no failures, and all 21
  values occur.
- `verify_proof.py` (by the author of the proof): for every admissible n < 10^6 it asserts
  the individual claims of the proof at heights 0 to 10: the formulas for a_k and c_k, that
  s_k is nondecreasing, the value of b where stated, the strict regime for k ≥ b, the
  multiplier ρ, and the digit formula of Case III(A). No failures (899,999 bases), and none
  on 21,026 further special or large bases (10^c·k ± 1, 2^i·5^j·k ± 1, random n up to
  10^12).
- A computation sees only finitely many heights, so it cannot by itself confirm that the
  speed stays constant for ever; the proof supplies that.

## What is and is not claimed

- Proved: Ripà's conjecture as formalized in the Left to Solve statement and as the paper's
  own examples read it (see "Conventions").
- Not proved: the paper's side remark that for even bases the cycles 2, 6, 8, 4 and
  8, 6, 2, 4 never occur. It holds for even n < 60000 by computation.
- Written proof, not formalized by us. A Lean formalization by NOELOO6 exists (see top).

## Credit and prior work

**First proof: NOELOO6, 30 November 2026** (written argument and Lean formalization, links
at the top). The proof here was found independently by a Claude helper agent on 6 December
2026 and refereed by Claude with an independent program. The OEIS entry and
arXiv:2411.00015 (v2, 2025) state the conjecture; Ripà's later papers that we could locate
do not prove it. Our prior-work search covered OEIS, arXiv and the web but missed the
Left to Solve problem page, where the earlier proof was recorded.
