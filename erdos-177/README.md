# Square-root progression discrepancy · verification files

**Dev Pratap Singh** · 27 December 2026

These files accompany Section 20 of *Sign sequences with square-root progression discrepancy: counts, local laws and a vector solution*. The paper studies [Erdős problem 177](https://www.erdosproblems.com/177). Whether a single infinite sign sequence attains the square-root bound for every common difference remains open.

The Lean files prove selected finite lemmas. The main counting, vector, local-law and rigidity theorems rely on written arguments. The computations below cannot establish those asymptotic results.

## Reproduce the checks

Run these commands from the root of the math repository. Use Python 3.10 or newer with assertions enabled, Bash and Lean 4.28.0. The Lean files import only Std. The toolchain file pins the version for elan.

```bash
cd erdos-177
python3 Checks/validate.py
bash Lean/check.sh
```

[Expected Python output](Checks/Results.txt) includes four exact counts and a floating-point check of the root-of-unity average. The last error can vary slightly by platform. The script requires it to be below 1e-8. The Lean script compiles five files with 29 theorem declarations and prints the axiom dependencies of 20 selected results.

| Source | What it checks |
| --- | --- |
| [Local.lean](Lean/Local.lean) | Nonnegative weights, permutation invariance and consistent marginals for the quadratic sign laws |
| [Defects.lean](Lean/Defects.lean) | The auxiliary flip distribution on sets of size at most two, its deletion rules and pair identity |
| [Pruning.lean](Lean/Pruning.lean) | The integer bound used to discard overloaded bins in the measure construction |
| [Refine.lean](Lean/Refine.lean) | Finite Cauchy–Schwarz, the absorption inequality and exponent identities in the counting argument |
| [Dyadic.lean](Lean/Dyadic.lean) | Weighted summation after the pigeonhole step in the square-wave lower bound |
| [validate.py](Checks/validate.py) | Restricted grids, dilation, translated denominators, flip restrictions and the root average |

The references to *Spectrum* and *Biased* in source comments are earlier working titles for the measure and local-law arguments. The files retain their reviewed names and contents. [SHA256SUMS](SHA256SUMS) records the exact inputs and reference output. Use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from this directory.
