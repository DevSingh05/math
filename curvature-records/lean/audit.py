"""Check the declarations in a fresh log against the published axiom inventory."""
from pathlib import Path
import re
import sys
from collections import Counter
from itertools import chain


def read(path):
    reports = {}
    for row in Path(path).read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row.strip().replace("does not depend on any axioms", "depends on axioms: []"))
        if not match:
            raise ValueError(f"Unexpected output: {row}")
        name, axioms = match.groups()
        if name in reports:
            raise ValueError(f"Repeated declaration: {name}")
        bucket = frozenset(axioms.split(', ')) if axioms else frozenset()
        if not bucket <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(f"Unexpected axiom at {name}: {bucket}")
        reports[name] = bucket
    return reports


if __name__ == '__main__':
    folder = Path(__file__).parent
    expected = read(folder/'axioms.txt')
    count = sum(len(re.findall(r'^#print axioms ', f.read_text(), re.M))
                for f in folder.glob('*.lean'))
    if count != len(expected) or count != 196:
        raise ValueError(f'Unexpected inventory size: {count} vs {len(expected)}')
    actual = read(sys.argv[1])
    if actual != expected:
        raise ValueError('Axiom reports differ from the source edition')
    print(len(actual), 'reports checked')
    print(dict(Counter(chain.from_iterable(actual.values()))))
