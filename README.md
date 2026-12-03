# Nonogram Solver

[![Competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/thelxy535/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/thelxy535/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver in a single TypeScript file, built for
make.fun's ["Build the best nonogram solver, 2 December 2026"](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty.

## How it works

- **Exact line solving** — each row and column is solved by a forward/backward
  feasibility DP over all placements consistent with the known cells; cells
  that agree across every feasible placement are fixed. Lines are propagated
  to a fixpoint with dirty-row/column flags, so a trial only re-solves the
  lines it touches.
- **Full probing** — every unknown cell is tried both ways. A value that
  contradicts fixes the cell the other way (adopting the surviving trial's
  whole propagated grid), and cells the two trials agree on are forced in
  every solution. Probing repeats in sweeps until nothing moves; a sweep
  that forces almost nothing is abandoned early, so probe-resistant puzzles
  do not eat the budget.
- **Backtracking search** — when inference stalls, the search branches on the
  most constrained line's placements (or the best probed cell), with the
  placement order fixed by the clue. Every budget is counted in line solves,
  never wall-clock time, so two runs are byte-identical.
- **Budgets** — a per-puzzle line-solve cap (120k/200k/150k by size) plus a
  global 950k cap for the whole set, keeping the run well inside the 60 s
  wall even on a slower machine. An unsolved puzzle still answers with a
  complete all-empty grid (valid format, 0 points) so the run always passes.

## Usage

```sh
node main.ts
```

Reads `puzzle.txt` from each directory under `$MAKEFUN_INPUT_DIR` and writes
`solution.txt` (`#` filled, `.` empty, one line per row) under
`$MAKEFUN_OUTPUT_DIR`. Set `NONO_DEBUG=1` for per-puzzle stats on stderr.

## Practice-set results

Official scorer on the kit practice set (10 puzzles):

| Puzzle | Size | Result |
| --- | --- | --- |
| i001 | 22×17 | solved |
| i002 | 23×20 | solved |
| i003 | 30×24 | solved |
| i004 | 26×21 | solved |
| i005 | 44×43 | solved |
| i006 | 49×40 | solved |
| i007 | 61×66 | not solved |
| i008 | 60×67 | not solved |
| i009 | 65×69 | not solved |
| i010 | 65×68 | not solved |

**Score 600,000** (6/10 solved, 10/10 answered, passed) in **16.2 s** total —
the house baseline (line-guess 1.0.0) scores **200,000** on the same set.
The four 60–70 puzzles are not line-solvable and resist probing; the
reference search in the kit cannot solve them either within its budget.

## License

MIT
