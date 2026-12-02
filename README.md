# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202&ref=81228bnq)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/zws0a929/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202&ref=81228bnq)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/zws0a929/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202&ref=81228bnq)

A nonogram solver in plain JavaScript (Node 22 runs it as `main.ts`): exact line DP, constraint propagation, cell probing, and depth-first backtracking, all budgeted by counted work so two runs write byte-identical outputs.

## Solver

- **Exact line DP:** forward/backward feasibility tables over block placements. The cells every feasible placement agrees on are forced; zero feasible placements is a contradiction. A counting DP also gives per-cell fill fractions and can sample a feasible placement uniformly.
- **Propagation:** a dirty queue re-solves only the lines whose cells changed, until a fixed point, a contradiction, or a solved grid. A one-cell trial costs about two line solves.
- **Cell probing:** every unknown cell is tried filled and empty, pass after pass until a full pass moves nothing. A value that contradicts is ruled out; cells both trials agree on are set. Probing runs at the root (for grids with at most 3,000 unknowns) and at deeper nodes while the unknown count is at most 2,000, where it is cheap and strong; on a wide-open grid a probe pass costs a lot and settles almost nothing, so it is skipped there.
- **Backtracking:** depth-first on the first unknown cell of the line with the fewest unknowns, filled first.
- **Fixed work budget:** 120,000 line solves per puzzle, counted, never clocked, so the answer never depends on machine speed. If the budget runs out, the entry still answers in format with the line-solved partial grid (unknowns as `.`).
- **Dependency-free, Node built-ins only.** No clock, no randomness, no environment reads as a source of variation.

## Measured results (practice set, grade-local)

- **Score 600,000 / 1,000,000** — 6 of 10 instances solved (i001–i006, every clue satisfied), the other four answered in format with partial grids.
- **House baseline (line-guess 1.0.0): 200,000** on the same set (it solves i001 and i003 only). This entry beats it.
- **Wall time: ~19 s** for the whole set on this machine (limit 60 s).
- **Determinism:** two runs write byte-identical outputs.
- The four 60–70-cell instances resist this exact search: line solving settles ~2 of ~4,000 cells, single-cell probing settles ~1, and the backtracking tree is far larger than the work budget. That is the known open gap, not a claim of solving them.

## Size

- `main.ts` 588 lines, 20,104 bytes; the whole entry (main.ts + README + LICENSE) is well under the 1 MiB repository limit.
