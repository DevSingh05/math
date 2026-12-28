The minimum Nieuwland number among tetrahedra
Dev Pratap Singh, version 2

Extract this ZIP, then run both commands in the extracted directory with
Python 3.10 or newer. Keep assertions enabled. Only the standard library
is needed.

    python3 -B check_far.py coverage.txt
    python3 -B review_gram.py --coarse coverage.txt

The first program works in barycentric coordinates. The second uses the
regular reference tetrahedron and tests the trace and determinant on the
specified plane. Each verifies 150 roots, 223224 splits and 223374 leaves.
Both use the coefficient 1/20. The algebraic sharp result is a separate
calculation in Sharp-stability.zip with its own data and verifier.

Passage used a floating point search to propose witnesses. To explore the
same parameter settings with a C++17 compiler, compile finer.cpp with -O3
and keep palette.txt in the working directory. Run the executable with
arguments .05 .25 800000 -1 .0396 .58. Its output is a proposed tree on
standard output. Numerical decisions can differ between platforms.
Always verify any new tree with the integer programs above.
