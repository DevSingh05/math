The minimum Nieuwland number among tetrahedra, version 3
Dev Pratap Singh

With Python 3.10 or newer and assertions enabled, from this directory run

    python3 -B check_sharp.py coverage.txt
    python3 -B review_gram.py coverage.txt
    python3 -B negative_controls.py

The first two programs independently reconstruct the 150 roots and 303,793
bisections. They check the same 303,943 leaves by barycentric coordinates
and a reference Gram matrix respectively. The record counts are 1,299
exclusions, 22,116 height reductions, 279,676 affine actions and 852
neighborhood cases. The last command tests corrupted data in memory.

These checks cover the finite subdivision. For the full proof, including
the geometrical implications and the matching upper bound, build the
separate Lean supplement. No external arithmetic program is trusted by
the formal theorem.
