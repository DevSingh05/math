# Reproducing the fourth edition

The first eleven sections of [the paper](Chords.pdf) retain the earlier arguments. Use the [third-edition guide](https://github.com/DevSingh05/math/blob/3ad1db3f4d61e134f120657d0c1b683253209a70/progression-discrepancy/v3/REPRODUCE.md) for their inputs, including the 30-row calculation. Section 12 keeps that upper comparison. It changes the graph charge, the good-step bound and the mass threshold.

## Two graph calculations

In this directory, with a C++17 compiler supporting signed 128-bit arithmetic, run

~~~sh
build="$(mktemp -d)"
for name in PhaseForward PhaseReverse; do
  c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "checks/$name.cpp" -o "$build/$name"
  "$build/$name" >"$build/$name.log"
  diff "reports/$name.log" "$build/$name.log"
done
python3 checks/Margin.py
~~~

The [forward](reports/PhaseForward.log) and [backward](reports/PhaseReverse.log) scans use different enclosures. Both should finish with the same line.

~~~text
verified 27393/4000 vertices 4294296 edges 57625176
~~~

The [rounding arguments](https://github.com/DevSingh05/math/blob/3ad1db3f4d61e134f120657d0c1b683253209a70/progression-discrepancy/v3/checks/Frequency.md) still apply. The new numerator is 27393 with denominator 4000. In the forward computation, the terms in the two discounts divide exactly by four because the fixed scale is a multiple of four. The new denominator of the upward logarithmic rounding is 8000. In the reverse computation the logarithmic scale is $27393\cdot250MD=3590455296000000000$ in the program's notation. It fits in the signed 64-bit storage used there. The larger products use signed 128-bit arithmetic.

## Formal checks

Use a checkout with the original and third-edition Lean sources in their original directories. From a built Mathlib project using Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, run

~~~sh
lake env sh /absolute/path/to/progression-discrepancy/v4/lean/verify.sh
~~~

- [NewMargin](reports/NewMargin.log) verifies the comparison margin and bounds from the given variance estimates.
- [NewCount](reports/NewCount.log) deduces the fourth-root count assuming the two analytic estimates with the new constants. It includes a version using the individual row inequalities.
- [NewDigits](reports/NewDigits.log) checks the numerical exponents, mass losses and the final contradiction conditional on the hit estimates.

The construction of the spectral measure, continued-fraction bounds, interval enclosures, averaging and asymptotic estimates require the written argument. The comparison of the recorded dependency lists does not independently establish those inputs.

Compile [the source](Chords.tex) with pdfLaTeX three times in a new directory. The [hash manifest](SHA256SUMS) covers this edition except for the manifest itself.

## Earlier numerical notes

These notes accompany the earlier calculations used in Sections 1 to 11. Their targets are the original ones for those sections.

- [The first backward check](checks/ChordsReverse.md)
- [Interlaced lengths](checks/InterlacedReverse.md)
- [The grid and enclosures in Section 9](checks/Frequency.md)
