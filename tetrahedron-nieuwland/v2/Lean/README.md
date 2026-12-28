# Tetrahedron stability in Lean 4

Theorem 1.1 of the second edition improves the stability coefficient to $1/20$.
[Lower.lean](Lower.lean) states the exact inequality as `Tetra.stability` for every affinely independent four-tuple in Euclidean three-space. [SanityTransit.lean](SanityTransit.lean) gives the corresponding straight passage with clearance. [MatrixAudit.lean](MatrixAudit.lean) proves the equivalence to the matrix formulation, the minimum and its equality case. [Ratio.lean](Ratio.lean) proves that the infimum of the stability ratios over nonregular tetrahedra is the greatest admissible coefficient and that it is at least 185 times the original bound. This project does not assert the sharp coefficient from the separate computer-assisted supplement.

## Reproduction

Use elan with Lean 4.37.0, Python 3.10 or newer and the mathlib revision in [lakefile.toml](lakefile.toml). Run the following from this folder after unpacking the distribution. Use new paths for all output directories.

```sh
lake update
lake exe cache get
python3 -B build.py --out checked --jobs 4
python3 -B inspect_proof.py checked
python3 -B attack.py --objects checked --out negative-tests
```

With built dependencies already available, skip the two Lake commands and pass `--packages /path/to/.lake/packages` to the build and attack commands. The local project is compiled from source. The 221 certificate modules use kernel reduction and can take time. Fewer parallel jobs reduce memory use.

## Finite proof

[FarOrder.lean](FarOrder.lean) covers all required edge orderings by 150 root simplices. [KernelTree.lean](KernelTree.lean) checks the proof structure, [KernelFast.lean](KernelFast.lean) proves the fast arithmetic test sound, and [FarSound.lean](FarSound.lean) proves the interpolation and the scale comparison. The certificate supplies 223,224 bisections, 775 impossibility checks, 14,224 small-height reductions and 208,375 expansion checks. [Quarter.lean](Quarter.lean) treats heights below one quarter of the diameter. [Assemble.lean](Assemble.lean) combines the cases. The root proof uses the explicit source terms, so no external search program or parser is trusted by the formal statement.

Run `python3 -B check_far.py` for a standard-library replay of the integer tests. Run `python3 -B KernelBuild.py` in the complete project to compare the generated proof terms to the supplied files. It checks existing files and refuses any mismatch. The compact data and the generated modules encode the same tree.

For the optional comparison with Bence Hervay’s original definitions, run `python3 -B comparison/check_original.py --objects checked --out upstream`. It reads two pinned definition files and checks both hashes. To supply them locally, pass `--definitions /path/to/Definitions`. No external optimum is used.

[Verification record](Verification.txt) · [Sharp minimum and endpoint statements](Passage.lean)
