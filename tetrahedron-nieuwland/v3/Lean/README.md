# Sharp tetrahedron stability in Lean

The theorem [Tetra.sharp_stability](SharpStability.lean) states that the algebraic constant is the **greatest** admissible coefficient and the **least** quotient for nonregular tetrahedra. It includes a strict decimal enclosure. The same file proves the expanded formula in the squared-height parameter, the two equality cases, sharpness against every larger coefficient and a counterexample to rounding up the last digit.

## Build and inspect

Use Lean 4.37.0 through elan, mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and Python 3.10 or newer. From an extracted copy, run

```sh
lake update
lake exe cache get
python3 -B build.py --out checked --jobs 4
python3 -B inspect_proof.py checked
python3 -B attack.py --objects checked --out negative-tests
```

Each build and set of negative tests uses a fresh output directory. If dependencies are already built, skip the two Lake commands and pass `--packages /path/to/.lake/packages` to both build.py and attack.py. Lower the job count to reduce memory usage. The 301 subdivision modules account for most of the build time. The theorem requires no network access after dependencies are present.

The [verification record](Verification.txt) gives the checks performed on this release. The audit checks the import closure, source digests, availability of compiled objects, diagnostics and axiom reports. The attack script verifies rejection of deliberately altered claims and proof data in a separate directory. Such rejections alone do not establish that every changed claim is false. The general obstruction in `Tetra.Spike.sharpness` proves failure for every coefficient strictly above the exact one.

## Statement and dependencies

- [SharpNumber.lean](SharpNumber.lean) and [SharpFormula.lean](SharpFormula.lean) prove root existence, uniqueness, the 20-decimal bracket and agreement between the two parameterizations.
- [Lower.lean](Lower.lean) and [Assemble.lean](Assemble.lean) combine the normalized cases. [SanityTransit.lean](SanityTransit.lean) gives straight passage with clearance at every smaller positive scale.
- [FarSound.lean](FarSound.lean) proves soundness of interpolation, scale comparisons and the reduction to the neighborhood of the pyramid. [KernelCert.lean](KernelCert.lean) discharges all 150 roots using explicit proof terms. Run `python3 -B KernelBuild.py` to regenerate in memory and compare to the included modules. The theorem does not import the generator or its input.
- [SharperThin.lean](SharperThin.lean) proves the tilted small-height construction. [Left.lean](Left.lean), [LocalJoin.lean](LocalJoin.lean) and [RightSummary.lean](RightSummary.lean) handle both sides of the local transition. [RightTable.lean](RightTable.lean) checks each exact secant enclosure. Run make_secants.py from a new directory to regenerate it.
- [SpikeUpper.lean](SpikeUpper.lean) excludes growth for every stochastic matrix by support reduction, polynomial sign checks and analytic treatment of the contact cases. [UpperGeometry.lean](UpperGeometry.lean) and [PeakGeometry.lean](PeakGeometry.lean) relate the obstruction to physical tetrahedra. [SpikeSimilarity.lean](SpikeSimilarity.lean) relates the normalized edges to similarity.
- [Ratio.lean](Ratio.lean) and [PeakResults.lean](PeakResults.lean) separate the infimum from the claim that it is attained. [SharpStability.lean](SharpStability.lean) supplies the proved obstruction. The top-level theorem has no geometric or certificate hypotheses.
- [SideSet.lean](SideSet.lean) gives an equivalent definition using unlabelled finite sets and the Euclidean lengths calculated from coordinates. The optional upstream check uses [comparison/Original.lean](comparison/Original.lean).

To check against the two original definitions from Bence Hervay’s repository, run `python3 -B comparison/check_original.py --objects checked --out upstream`. The script checks both file digests before compiling. For an offline run add `--definitions /path/to/Definitions`. Only those two definition files are imported in this additional check.
