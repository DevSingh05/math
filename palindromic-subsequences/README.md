# Palindromic subsequences of binary words with no three equal consecutive letters: exact minima up to length 114 and the lengths at which the three-quarters bound holds

Dev Pratap Singh · 31 December 2026 · [Paper](Palindromes.pdf) · [LaTeX](Palindromes.tex)

Take a word of zeros and ones in which no letter occurs three times in a row. Delete letters so that what remains reads the same in both directions. Write m(n) for the length one can always keep from a word of length n.

Müllner and Ryzhikov ([arXiv:1901.07502](https://arxiv.org/abs/1901.07502), Conjecture 15) conjectured m(n) ≥ (3/4)(n − 2).

## Earlier work

- [Tyler B. Hughes](https://hexagonmath.org/abs/2612.04607v2) disproved the conjecture with a word of length 36 and observed by computer that the words W_m = (110)^(4m+1) (100110)^m (100)^(4m+1) keep only 22m + 3 letters for m ≤ 20.
- [Thomas Bezabeh](https://github.com/bezthom/palindrome-36) showed that 36 is the least length of a counterexample, that exactly two words of that length fail, and that the formula 22m + 3 holds for every m. So no bound of the form cn − O(1) can hold with c above 11/15.

None of these results is claimed here.

## New results

1. **Exact values.** m(n) for every n ≤ 114, by exhaustive search. The values for n ≤ 36 were known.
2. **Where the conjectured bound holds.** The inequality m(n) ≥ (3/4)(n − 2) holds exactly when n ≤ 35 or n is one of 37, 38, 39, 41, 42, 43, 45, 46, 47, 50, 51, 53, 54, 55, 58, 59, 62, 63, 67, 71, 75, 83. It fails for every n ≥ 84. The proof uses the exact values for n ≤ 83 and explicit words for every larger length.
3. **A conjecture.** For 2 ≤ n ≤ 84 the values satisfy m(n + 30) = m(n) + 22. We conjecture this for every n ≥ 2. It would give m(n) ≥ (11n − 21)/15 and make the constant 11/15 sharp.

The paper also contains a second proof of the formula for W_m, written as a dual certificate for a longest-common-subsequence problem. It is not needed for the new results.

## Verification

`cert/` holds the programs, data and saved outputs; `cert/README.txt` lists the commands.

- Two implementations of the exhaustive search agree for n ≤ 83. Lengths 84 to 114 were run with one of them.
- A separate AI review wrote a third search from scratch and reproduced every value up to n = 114. It also rechecked the certificates for W_m up to m = 60, plain enumeration up to n = 43, and all 1290 explicit words.
- No part is formalized in Lean. No specialist has reviewed the paper.
