# Fewest arrows so that every pair (or triple) has a common successor

An answer for $k=2$ and $k=3$ to
[MathOverflow question 78829](https://mathoverflow.net/questions/78829) (Ewan Delanoy, 2011,
no answers).

Take an oriented graph on $n$ vertices: arrows between some pairs, never in both directions,
no loops. It has property $S_k$ if every $k$ vertices have a common out-neighbour, a vertex
that all $k$ point to. Let $f(k,n)$ be the smallest number of arrows in such a graph. The
question asks for bounds on $f(k,n)$ when $k>1$. A comment in the thread guessed
$f(2,n)\le 4n$.

**Result.**

- $f(2,n)=3n$ for every $n\ge 7$, and no graph with property $S_2$ exists for $n<7$.
- $f(3,n)=9n$ for every $n\ge 19$, and none exists for $n<19$.
- $23n\le f(4,n)\le 33n$ for $n\ge 67$.
- For each fixed $k$, $f(k,n)=dn+c$ for all large $n$, where $d$ is the smallest minimum
  outdegree of any finite graph with property $S_k$ (the argument does not compute $d$ or $c$
  in general).

## Lower bound

Any set of at most $k$ vertices has a common successor (extend it to $k$ vertices).

*Step 1.* Let $X$ be a set of $k-1$ vertices and $C$ its set of common successors. Then
$|C|\ge k+1$. Indeed $C$ is not empty. If $|C|\le k$, then $C$ has a common successor $y$.
The set $X\cup\{y\}$ has a common successor $z$. Then $z\in C$, so $z\to y$; but also
$y\to z$. That is an arrow in both directions, which is not allowed.

*Step 2.* Put $d_{k-1}=k+1$ and $d_j=2d_{j+1}+1$. Claim: every set of $j$ vertices has at
least $d_j$ common successors. Let $X$ have $j$ vertices and let $B$ be its set of common
successors, with $b$ elements. For $v\in B$, the common successors of $X\cup\{v\}$ lie in $B$
and are out-neighbours of $v$, and there are at least $d_{j+1}$ of them. So every vertex of $B$
has outdegree at least $d_{j+1}$ inside $B$. An oriented graph on $b$ vertices has average
outdegree at most $(b-1)/2$, so $b\ge 2d_{j+1}+1=d_j$.

Taking $j=1$: every vertex has outdegree at least $d_1=(k+2)2^{k-2}-1$, which is $3, 9, 23$
for $k=2,3,4$. Taking $j=0$ (with $B$ all vertices): $n\ge 2d_1+1$, which is $7, 19, 47$.
Summing outdegrees, $f(k,n)\ge d_1 n$.

## Upper bound

*Adding a vertex.* In a graph with property $S_k$, pick a vertex $v$ of outdegree $d$. Add a
new vertex $v'$ that points to exactly the out-neighbours of $v$, with no arrows into $v'$.
The new graph still has property $S_k$: in any $k$-set, replace the new vertices by $v$; a
common successor of the resulting set is an out-neighbour of $v$, hence of every new vertex
too. This costs $d$ arrows per added vertex and can be repeated.

*Starting graphs.* On the residues mod $p$, put $x\to y$ when $y-x$ is a nonzero square. For
$p=7, 19, 67$ this is a tournament with all outdegrees $3, 9, 33$, and it has property
$S_2, S_3, S_4$ respectively (`verify.js` checks every pair, triple and 4-set). So
$f(2,n)\le 21+3(n-7)=3n$, $f(3,n)\le 171+9(n-19)=9n$ and $f(4,n)\le 33n$.

Together with the lower bound this gives the result for $k=2,3$.

## Why $f(k,n)$ is eventually $dn+c$

Let $d$ be the least minimum outdegree over all finite graphs with property $S_k$. Then
$f(k,n)\ge dn$, and the adding-a-vertex step gives $f(k,n)\le dn+C$ for a constant $C$ and all
large $n$. For $n>C$ an optimal graph must have a vertex of outdegree exactly $d$ (otherwise
it has at least $(d+1)n$ arrows), so adding a vertex to it gives $f(k,n+1)\le f(k,n)+d$. Hence
$f(k,n)-dn$ is a non-increasing sequence of non-negative integers, so it is eventually
constant.

## Check it

    node verify.js

It builds the three starting graphs, confirms there are no two-way arrows, checks all 21
pairs (p = 7), all 969 triples (p = 19) and all 766,480 four-sets (p = 67), and repeats the
check after adding two vertices.

## Prior work and status

- The quadratic-residue tournaments and the fact that 7 and 19 are the smallest orders of
  tournaments with $S_2$ and $S_3$ are classical (Erdős; Graham and Spencer; Szekeres and
  Szekeres). The new point is the exact arrow count when arrows may be missing.
- The thread has no answers. A web search and the sources Codex inspected did not turn up
  these counts. The proof is short, so this may be folklore. If it is in the literature,
  please open an issue and we will credit it.
- Checked as a written proof by a second reader, plus the exhaustive computer check of the
  starting graphs. Not formalised in Lean.

Produced with AI assistants: Codex (OpenAI) found and wrote the proof; Claude (Anthropic)
refereed it.
