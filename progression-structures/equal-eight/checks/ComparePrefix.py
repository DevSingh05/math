"""Expose the unordered list of rules before the final orbit test."""
import sys
from pathlib import Path
source = Path(sys.argv[1]).read_text()
old = 'if(!g)lines(x,y,w);'
assert source.count(old)==1
print(source.replace(old, r'if(!g)printf("%s %s %s\n", x.str, y.str, w.str);'))
