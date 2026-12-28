"""Compare the Taylor and exceptional-direction lists without discarding duplicates."""
import hashlib
from pathlib import Path
import sys

def read(p):
    rows = sorted(p.read_bytes().splitlines(keepends=True))
    if not all(s.endswith(b"\n") for s in rows):
        raise SystemExit(f"Unterminated line in {p}")
    return rows

def compare(kind, t, left, right):
    a, b = read(left), read(right)
    if a != b:
        raise SystemExit(f"{kind} mismatch at trace {t}")
    h = hashlib.sha256()
    for line in b:
        h.update(line)
    print(f"{kind} {t}  {len(b)} rows identical  {h.hexdigest()}")

if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("Use CompareAll.py PREFIX_DIR SECOND_DIR ORIGINAL_DIR")
    prefix, second, original = map(Path,sys.argv[1:])
    for t,d in ((6,-16),(10,16)):
        compare("Taylor",t,prefix/f"a{t}.txt",second/f"b{t}.txt")
        compare("Orbits",t,original/f"orbits-{t} {d}",second/f"z{t}.txt")
