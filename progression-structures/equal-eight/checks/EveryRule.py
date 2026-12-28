"""Optional exhaustive byte-for-byte comparison of the first rejection at every ordering.

Run with a fresh work directory. A pipe carries one byte per ordering, in
lexicographic order inside each row of a given matrix. No stream files are saved.
"""
from pathlib import Path
import os
import subprocess as sp
import sys

base = Path(__file__).resolve().parent
if len(sys.argv) not in (2, 3):
    raise SystemExit("Use python3 EveryRule.py NEW_DIRECTORY [PRIMARY_CHECKS_DIRECTORY]")
work = Path(sys.argv[1]).resolve()
work.mkdir()
primary = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else base
cxx = os.environ.get("CXX", "clang++")


def instrument(source, name, replacements):
    text = source.read_text()
    for label, replacement in replacements:
        if text.count(label) != 1:
            raise SystemExit(f"Expected a unique insertion position for {label!r} in {source}")
        text = text.replace(label, replacement)
    cpp = work / f"{name}.cpp"
    cpp.write_text(text)
    binary = work / name
    sp.run([cxx, "-O3", "-std=c++17", str(cpp), "-o", str(binary)], check=True)
    return str(binary)


first = instrument(primary / "OrbitPass.cpp", "Send", [
    ("for(auto&x:all[0])", """
    vector<unsigned char> sent;
    sent.reserve(all[0].size()*all[1].size()*all[2].size());
    for(auto&x:all[0])"""),
    ("if(!image(x.alt,y.alt,w.alt))continue;",
     "if(!image(x.alt,y.alt,w.alt)){sent.push_back(0); continue;}"),
    ("if(!g)lines(x,y,w);", "sent.push_back(g ? g:10);"),
    ('  }\n  fprintf(stderr,"T %d', """
    for(auto row:m)for(int i:row)if(putchar(i)==EOF)abort();
    if(fwrite(sent.data(),1,sent.size(),stdout)!=sent.size())abort();
  }
  fprintf(stderr,"T %d"""),
])
second = instrument(base / "Second.cpp", "Receive", [
    ("char digits[9]{};", "char digits[9]{}; size_t position;"),
    ("for(const auto &s:words) {", "size_t rank=0; for(const auto &s:words) {"),
    ("Word a;", "Word a; a.position=rank++;"),
    ("uint64_t matrix=0", """
    for(auto &e:words) sort(e.second.begin(),e.second.end());
    uint64_t matrix=0"""),
    ("parity++;", """
        parity++;
        for(auto row:m)for(auto t:row)if(getchar()!=t)abort();
        size_t total=a.second.size()*b.second.size()*c.second.size();
        vector<unsigned char> expected(total),actual(total,0);
        if(fread(expected.data(),1,total,stdin)!=total)abort();"""),
    ("results[stop]++;", """
                results[stop]++;
                size_t idx=(s.position*b.second.size()+t.position)*c.second.size()+u.position;
                actual[idx]=stop ? stop:10;"""),
    ("    }\n    int close1", """
        if(actual!=expected)abort();
    }
    if(getchar()!=EOF)abort();
    int close1"""),
])
cases = sp.check_output([sys.executable, "-B", primary / "UniformCases.py"])
for trace, det in (("6", "-16"), ("10", "16")):
    with sp.Popen([first, trace, det, "8"], stdin=sp.PIPE, stdout=sp.PIPE) as send:
        # Supply the primary input from a short-lived writer to avoid either
        # pipe waiting for the other on systems with small pipe buffers.
        with sp.Popen([second, trace, work / f"b{trace}.txt", work / f"z{trace}.txt"],
                      stdin=send.stdout) as recv:
            send.stdout.close()
            send.stdin.write(cases)
            send.stdin.close()
            if send.wait() or recv.wait():
                raise SystemExit("The first-rejection comparison failed")
    print("Identical first rejection or acceptance on every rule at trace",trace,flush=True)
