# Rubik's Cube Solver

A two-phase (Kociemba) solver for the 3x3x3 cube, written from scratch for
make.fun's `rubiks-cube-solver-01-run-20261206` competition.

## How it works

`main.ts` (Node 22, no dependencies) reads the ten scrambled cubes from
`/input/<id>/cube.txt` and writes a move string to `/output/<id>/solution.txt`
for each. It implements Kociemba's two-phase algorithm with coordinate-based
IDA* search:

- **Phase 1** reaches the subgroup G1 (all corners and edges oriented, UD-slice
  edges in the UD slice) using twist (3^7), flip (2^11) and UD-slice (C(12,4))
  coordinates.
- **Phase 2** solves inside G1 using corner permutation (8!), U/D-edge
  permutation (8!) and UD-slice permutation (4!) coordinates, with only the
  ten G1 moves.
- **Three axis frames:** the cube is solved in three orientations (UD, RL, FB
  as the slice axis) and the shortest solution is kept; a frame is skipped
  once the best total is 17 or less.
- **Full phase-1 enumeration:** phase-1 solutions are enumerated at the
  minimal depth and two depths deeper across eight deterministic move
  orderings (up to 300 per ordering/depth), deduplicated by the G1 state, and
  tried in order of (phase-1 length + phase-2 lower bound), each phase-2 run
  bounded by "must beat the current best total".
- Pruning tables are computed at startup by BFS (nothing large is shipped, so
  the repository stays far under the 1 MiB cap).
- Search budgets are fixed node counts, never the wall clock, so two runs
  produce byte-identical output.

## Verified results

- Practice set: **652,124** vs house baseline two-phase 1.0.0 **585,405**
  (solution lengths 21, 20, 20, 20, 19, 19, 21, 19, 20, 21).
- Three freshly drawn random sets: 671,852 / 667,838 / 699,952
  (mean 672,942 over practice + 3 random sets, vs 640,932 for the previous
  run's solver on the same sets).
- Runtime ~14 s for a set of 10 on this machine (limit is 60 s); deterministic
  (two runs byte-identical); `grade-local --driver process` reproduces the
  practice score.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
