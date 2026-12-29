"""Check every recorded declaration and the dependency allowlist."""
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parents[1]
logs = Path(sys.argv[1]) if len(sys.argv) > 1 else base / "reports"
permitted = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
count = 0
for f in sorted((base/"lean").glob("*.lean")):
    s = f.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", s), f
    expected = re.findall(r"^#print axioms (\S+)", s, re.M)
    lines = (logs/(f.stem+".log")).read_text().strip().splitlines()
    assert expected and len(expected) == len(lines), (f, len(expected), len(lines))
    for name, line in zip(expected, lines):
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        assert match, line
        full, deps = match.groups()
        assert full == name or full.endswith("."+name), (full, name)
        assert full not in seen, full
        seen.add(full)
        if deps:
            assert set(deps.split(", ")) <= permitted, line
    print(f"{f.stem:<17} {len(expected):3d}")
    count += 1
print(f"{count} Lean modules, {len(seen)} distinct axiom reports. Standard dependencies only.")
