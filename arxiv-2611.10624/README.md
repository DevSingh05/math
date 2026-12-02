# Kawamura's minimum-period density conjecture for pinwheel scheduling fails for a₁ = 6, 7, 8

**Pinwheel scheduling.** An instance is a list of positive integers A = (a₁ ≤ a₂ ≤ … ≤ aₙ). It is
*schedulable* if one task can be performed per day, forever, so that task i is performed at least
once in every a_i consecutive days. Its density is D(A) = 1/a₁ + … + 1/aₙ.

**The conjecture.** Stated as Conjecture 2 (attributed to Kawamura, 2025) in
[arXiv:2611.10624](https://arxiv.org/abs/2611.10624), and as Conjecture 3 in
[arXiv:2510.24068](https://arxiv.org/abs/2510.24068):

> If an integer-valued instance A = (a₁, a₂, …, aₙ) satisfies D(A) ≤ 1 − (a₁ − 1)/(a₁(a₁ + 1)),
> then A is schedulable.

For a₁ = 2 and 3 the bound is 5/6, which is Kawamura's theorem. The case a₁ = 4 (bound 17/20) is
proved in arXiv:2611.10624.

**Result.** The conjecture is false for a₁ = 6, 7 and 8. These instances are not schedulable, for
every value of M:

| a₁ | Instance | Density of the first tasks | Conjectured bound | Within the bound when |
|---|---|---|---|---|
| 6 | (6, 7, 7, 7, 7, 13, 27, 35, M) | 3091/3510 ≈ 0.88063 | 37/42 ≈ 0.88095 | M ≥ 3072 |
| 7 | (7, 7, 8, 8, 8, 8, 16, 23, M) | 2297/2576 ≈ 0.89169 | 25/28 ≈ 0.89286 | M ≥ 859 |
| 8 | (8, 8, 9, 9, 9, 9, 9, 18, 26, M) | 421/468 ≈ 0.89957 | 65/72 ≈ 0.90278 | M ≥ 312 |

So, for example, (7, 7, 8, 8, 8, 8, 16, 23, 859) has density below 25/28 and cannot be scheduled.
Since M can be arbitrarily large, the bound fails by a fixed margin: 4/12285 for a₁ = 6, 3/2576 for
a₁ = 7 and 1/312 for a₁ = 8.

This is a computer result. There is no hand proof and no Lean proof here. The case a₁ = 5 is not
settled: a search over periods up to 60 with at most 9 tasks found no counterexample.

## Why the last task does not matter

Take the tasks without M and allow idle days. If the full instance were schedulable, deleting the
M-task from its schedule would give a valid schedule of the other tasks with infinitely many idle
days. `check.c` shows that no such schedule exists: every valid schedule of the first tasks idles
only finitely often. Hence no M works.

## Checking it

    cc -O2 -o check check.c
    ./check 7 7 8 8 8 8 16 23        # 4 seconds, 150 MB
    ./check 6 7 7 7 7 13 27 35       # 10 seconds, 350 MB
    ./check 8 8 9 9 9 9 9 18 26      # 100 seconds, 3.5 GB

Each prints `all-fresh state CANNOT idle infinitely often`. Output of these runs is in
[`logs/check.log`](logs/check.log).

`check.c` (70 lines) works on the whole state space, with no pruning. A state records, for each
task, how many more days it may wait. It computes the set of states from which some valid schedule
idles infinitely often, as a nested fixed point, and reports whether the starting state is in it.

Controls, same program:

- Relaxing one period makes the first two schedulable with idle days: `./check 7 7 8 8 8 8 16 24`
  and `./check 6 7 7 7 7 13 27 36` print `CAN idle infinitely often`.
- Known cases come out right: (2, 3, M) and (4, 5, 5, 5, M) cannot be scheduled, (2, 4, 8, M) can.
- `crosstest.py` compares `check` with a slow reference (explicit graph and strongly connected
  components) on random small instances: no disagreement.

Two more programs, written separately and sharing no code with `check.c`, are in `other/`:

| Program | What it does | Agrees on |
|---|---|---|
| `other/exact_instance.py` | Decides one full instance, including the M-task, exactly | (7,7,8,8,8,8,16,23,859) and (6,7,7,7,7,13,27,35,3072): unschedulable (`logs/exact_7.log`, `logs/exact_6.log`) |
| `other/reachable.c` | Same question as `check.c`, on reachable states only, different algorithm | all three instances (`logs/reachable.log`; first argument is the log2 of its hash-table size) |

## Prior work

On 2026-11-29 I looked for an earlier counterexample and found none: arXiv:2611.10624 (v1) and
arXiv:2510.24068 (v4) both state the conjecture as open; nothing on GitHub (issue and code search
for both arXiv numbers, including the-omega-institute/trureturing), on isitsolved.com, or by web
search. I could not read the original source of the conjecture (A. Kawamura, *Perpetual scheduling
under frequency constraints*, AFSA 2025, pp. 353–361), so the statement used here is the one quoted
in the two arXiv papers. If an earlier report exists, please open an issue and I will credit it.

## Credits

Found on 2026-11-29 by Dev Pratap Singh. The search and the programs were produced with AI
assistance (Claude, Anthropic). MIT license.
