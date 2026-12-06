// Rubik's Cube solver for rubiks-cube-solver-01 (written from scratch for this entry).
//
// Kociemba's two-phase algorithm, coordinate based, IDA* search:
//   Phase 1: reach the subgroup G1 (all corners/edges oriented, UD-slice edges in
//     the UD slice) using twist (3^7), flip (2^11) and UD-slice (C(12,4)) coordinates.
//   Phase 2: solve inside G1 using corner permutation (8!), U/D-edge permutation
//     (8!) and UD-slice permutation (4!) coordinates, with only the 10 G1 moves
//     (U, U2, U', D, D2, D', R2, L2, F2, B2).
// Pruning tables are computed at startup by BFS (nothing large is shipped, so the
// repository stays far under the 1 MiB cap). Search budgets are fixed node counts,
// never the wall clock, so two runs produce identical output.
//
// Cube model: cubie arrays cp/co (8 corners), ep/eo (12 edges); corners
// URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
// Facelet strings are Kociemba's order (faces U,R,F,D,L,B, nine facelets each).
// A move number is face*3+power: power 0 = quarter turn, 1 = half turn,
// 2 = counter-quarter turn. Faces: U=0, R=1, F=2, D=3, L=4, B=5.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const s of ['', '2', "'"]) MOVE_NAMES.push(FACES[f] + s);

// The six basic face turns: corner/edge permutation and orientation change.
// (The kit's cube model: the move definitions the checker replays.)
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Facelet positions (0-based into the 54-letter string) of each corner/edge.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---- small combinatorics ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const POW2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048];
function C(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// ---- facelet string -> cubie cube (null when the string names no cube) ----
function fromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[CORNER_FACELET[i][ori]], c1 = s[CORNER_FACELET[i][(ori + 1) % 3]], c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === c0 && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

function isSolvedCube(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Apply one basic face turn (face 0..5) to cubie arrays, in place.
function applyFace(cp, co, ep, eo, f) {
  const m = BASIC[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = m.cp[i]; ncp[i] = cp[s]; nco[i] = (co[s] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = m.ep[i]; nep[i] = ep[s]; neo[i] = (eo[s] + m.eo[i]) & 1; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}

// Apply move number m (face*3+power) to cubie arrays, in place.
function applyMove(cp, co, ep, eo, m) {
  const f = (m / 3) | 0, times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyFace(cp, co, ep, eo, f);
}

// ---- coordinates ----
// twist: base-3 digits co[0..6]; co[7] follows from sum co = 0 (mod 3).
function toTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * POW3[i]; return t; }
function fromTwist(t, co) {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
}
// flip: base-2 digits eo[0..10]; eo[11] follows from sum eo = 0 (mod 2).
function toFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] * POW2[i]; return f; }
function fromFlip(f, eo) {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; f >>= 1; sum += eo[i]; }
  eo[11] = sum & 1;
}
// UD slice: rank of the sorted positions of the 4 slice edges (ep values 8..11)
// in the combinatorial number system; solved cube (positions 8,9,10,11) = 494.
function toSlice(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return C(p[0], 1) + C(p[1], 2) + C(p[2], 3) + C(p[3], 4);
}
function fromSlice(idx, ep) {
  const p = [0, 0, 0, 0];
  for (let j = 3; j >= 0; j--) {
    let v = 0;
    while (C(v + 1, j + 1) <= idx) v++;
    p[j] = v; idx -= C(v, j + 1);
  }
  let s = 0, n = 0;
  for (let i = 0; i < 12; i++) {
    if (s < 4 && i === p[s]) { ep[i] = 8 + s; s++; }
    else { ep[i] = n; n++; }
  }
}
// permutation index (factorial number system) of an array holding 0..n-1.
function permIndex(a) {
  const n = a.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function permFrom(idx, n, a) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], d = (idx / f) | 0;
    idx %= f;
    a[i] = avail.splice(d, 1)[0];
  }
}
function toCP(cp) { return permIndex(cp); }
function toEP(ep) { return permIndex(ep.slice(0, 8)); } // U/D edges in slots 0..7
function toSP(ep) { // slice edges (values 8..11) in slots 8..11, as 0..3
  const a = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8];
  return permIndex(a);
}

// ---- move tables (computed at startup) ----
// Phase-1 coordinates use all 18 moves; phase-2 coordinates use the 10 G1 moves.
const MOVES2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const MOVE2_INDEX = new Map(MOVES2.map((m, i) => [m, i]));

let twistMove, flipMove, sliceMove; // Uint16Array: [coord * 18 + move]
let cpMove, epMove; // Uint16Array: [coord * 10 + move2-index]
let spMove; // Uint8Array: [coord * 10 + move2-index]

function buildMoveTables() {
  twistMove = new Uint16Array(2187 * 18);
  flipMove = new Uint16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const cp0 = cp.slice(), ep0 = ep.slice();
  for (let t = 0; t < 2187; t++) {
    fromTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const c2 = cp0.slice(), o2 = co.slice(), e2 = ep0.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, m);
      twistMove[t * 18 + m] = toTwist(o2);
    }
  }
  for (let f = 0; f < 2048; f++) {
    fromFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const c2 = cp0.slice(), o2 = co.slice(), e2 = ep0.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, m);
      flipMove[f * 18 + m] = toFlip(f2);
    }
  }
  for (let s = 0; s < 495; s++) {
    fromSlice(s, ep);
    for (let m = 0; m < 18; m++) {
      const c2 = cp0.slice(), o2 = co.slice(), e2 = ep.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, m);
      sliceMove[s * 18 + m] = toSlice(e2);
    }
  }
  cpMove = new Uint16Array(40320 * 10);
  epMove = new Uint16Array(40320 * 10);
  spMove = new Uint8Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    permFrom(c, 8, cp);
    for (let mi = 0; mi < 10; mi++) {
      const c2 = cp.slice(), o2 = co.slice(), e2 = ep0.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, MOVES2[mi]);
      cpMove[c * 10 + mi] = toCP(c2);
    }
  }
  for (let e = 0; e < 40320; e++) {
    permFrom(e, 8, ep);
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (let mi = 0; mi < 10; mi++) {
      const c2 = cp0.slice(), o2 = co.slice(), e2 = ep.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, MOVES2[mi]);
      epMove[e * 10 + mi] = toEP(e2);
    }
  }
  for (let s = 0; s < 24; s++) {
    permFrom(s, 4, cp); // reuse cp as scratch for the 4 slice values
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + cp[i];
    for (let mi = 0; mi < 10; mi++) {
      const c2 = cp0.slice(), o2 = co.slice(), e2 = ep.slice(), f2 = eo.slice();
      applyMove(c2, o2, e2, f2, MOVES2[mi]);
      spMove[s * 10 + mi] = toSP(e2);
    }
  }
}

// ---- pruning tables (BFS from the goal, computed at startup) ----
let sliceTwistPrun, sliceFlipPrun; // Uint8Array, indexed [slice * 2187 + twist] / [slice * 2048 + flip]
let cpSlicePrun, epSlicePrun; // Uint8Array, indexed [perm * 24 + slicePerm]

function bfsPrune(sizeA, sizeB, moveA, moveB, nMoves, goalA, goalB) {
  const total = sizeA * sizeB;
  const dist = new Uint8Array(total).fill(255);
  const queue = new Int32Array(total);
  let head = 0, tail = 0;
  const g = goalA * sizeB + goalB;
  dist[g] = 0; queue[tail++] = g;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ni = moveA[baseA + m] * sizeB + moveB[baseB + m];
      if (dist[ni] === 255) { dist[ni] = d + 1; queue[tail++] = ni; }
    }
  }
  return dist;
}

function buildPruningTables() {
  sliceTwistPrun = bfsPrune(495, 2187, sliceMove, twistMove, 18, 494, 0);
  sliceFlipPrun = bfsPrune(495, 2048, sliceMove, flipMove, 18, 494, 0);
  cpSlicePrun = bfsPrune(40320, 24, cpMove, spMove, 10, 0, 0);
  epSlicePrun = bfsPrune(40320, 24, epMove, spMove, 10, 0, 0);
}

// ---- search budgets (fixed node counts: deterministic, never the clock) ----
const P1_NODE_BUDGET = 4000000;
const P1_SOLUTIONS_MIN = 300;
const P1_SOLUTIONS_PER_ORDER = 300;
const P2_NODE_BUDGET = 200000;
const P2_RETRY_BUDGET = 1500000;
const P2_MAX_DEPTH = 18;
const P1_MAX_DEPTH = 12;
const P1_EXTRA_MAX_DEPTH = 13;
// Hard cap on search nodes per cube (deterministic): bounds worst-case time.
const MAX_FRAME_NODES = 12000000;
const MAX_CUBE_NODES = 30000000;

// Deterministic move orderings used to diversify the phase-1 solutions found
// (different orders lead the DFS to different G1 states).
function makeOrderings() {
  const facePerms = [
    [0, 1, 2, 3, 4, 5], [5, 4, 3, 2, 1, 0], [2, 3, 0, 1, 5, 4], [3, 2, 1, 0, 4, 5],
    [1, 0, 4, 5, 2, 3], [4, 5, 1, 0, 3, 2], [0, 3, 1, 4, 2, 5], [5, 2, 4, 1, 3, 0],
  ];
  const orders = [];
  for (let i = 0; i < 8; i++) {
    const o = [];
    const pw = (i % 2 === 0) ? [0, 1, 2] : [2, 1, 0];
    for (const f of facePerms[i]) for (const p of pw) o.push(f * 3 + p);
    orders.push(o);
  }
  return orders;
}
const ORDERINGS = makeOrderings();

// Phase-1 DFS at one fixed depth; collects up to maxSolutions solutions of
// length >= minLen (minLen = depth collects only exact-length solutions).
// Moves on the same face twice in a row are skipped, and for an axis pair
// (U/D, R/L, F/B) only one order is tried, since the two faces commute.
function dfsPhase1AtDepth(t0, f0, s0, depth, maxSolutions, nodeBudget, minLen, order) {
  const solutions = [];
  let nodes = 0, overBudget = false, stop = false;
  const path = new Array(depth);
  function rec(t, f, s, d, prevFace) {
    if (stop) return;
    nodes++;
    if (nodes > nodeBudget) { overBudget = true; stop = true; return; }
    const h = Math.max(sliceTwistPrun[s * 2187 + t], sliceFlipPrun[s * 2048 + f]);
    if (h === 0) {
      if (d >= minLen) {
        solutions.push(path.slice(0, d));
        if (solutions.length >= maxSolutions) stop = true;
      }
      return;
    }
    if (d + h > depth) return;
    for (let oi = 0; oi < 18; oi++) {
      const m = order[oi];
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && prevFace < 3 && face === prevFace + 3) continue;
      path[d] = m;
      rec(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m], d + 1, face);
      if (stop) return;
    }
  }
  rec(t0, f0, s0, 0, -1);
  return { solutions, nodes, overBudget };
}

// Phase-1 iterative deepening: solutions at the minimal depth found.
function searchPhase1(t0, f0, s0, maxSolutions, nodeBudget) {
  const h0 = Math.max(sliceTwistPrun[s0 * 2187 + t0], sliceFlipPrun[s0 * 2048 + f0]);
  let nodes = 0;
  for (let d = h0; d <= P1_MAX_DEPTH; d++) {
    const r = dfsPhase1AtDepth(t0, f0, s0, d, maxSolutions, nodeBudget - nodes, 0, ORDERINGS[0]);
    nodes += r.nodes;
    if (r.solutions.length > 0) return { solutions: r.solutions, depth: d, nodes, overBudget: false };
    if (r.overBudget) return { solutions: [], depth: -1, nodes, overBudget: true };
  }
  return { solutions: [], depth: -1, nodes, overBudget: false };
}

// Phase-2 DFS at one fixed depth; returns the first (shortest) solution.
function dfsPhase2AtDepth(cp0, ep0, sp0, depth, nodeBudget) {
  let nodes = 0, overBudget = false, found = null;
  const path = new Array(depth);
  function rec(cp, ep, sp, d, prevFace) {
    if (found !== null || overBudget) return;
    nodes++;
    if (nodes > nodeBudget) { overBudget = true; return; }
    const h = Math.max(cpSlicePrun[cp * 24 + sp], epSlicePrun[ep * 24 + sp]);
    if (h === 0) { found = path.slice(0, d); return; }
    if (d + h > depth) return;
    for (let mi = 0; mi < 10; mi++) {
      const m = MOVES2[mi];
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && prevFace < 3 && face === prevFace + 3) continue;
      path[d] = m;
      rec(cpMove[cp * 10 + mi], epMove[ep * 10 + mi], spMove[sp * 10 + mi], d + 1, face);
      if (found !== null || overBudget) return;
    }
  }
  rec(cp0, ep0, sp0, 0, -1);
  return { solution: found, nodes, overBudget };
}

// Phase-2 iterative deepening from the heuristic up to maxDepth (inclusive).
// Returns the shortest phase-2 solution of length <= maxDepth, or null.
function searchPhase2(cp0, ep0, sp0, nodeBudget, maxDepth) {
  const h0 = Math.max(cpSlicePrun[cp0 * 24 + sp0], epSlicePrun[ep0 * 24 + sp0]);
  if (h0 > maxDepth) return { solution: null, nodes: 0, overBudget: false };
  let nodes = 0;
  for (let d = h0; d <= maxDepth; d++) {
    const r = dfsPhase2AtDepth(cp0, ep0, sp0, d, nodeBudget - nodes);
    nodes += r.nodes;
    if (r.solution !== null) return { solution: r.solution, nodes, overBudget: false };
    if (r.overBudget) return { solution: null, nodes, overBudget: true };
  }
  return { solution: null, nodes, overBudget: false };
}

// Merge consecutive moves on the same face (U U' cancels, U U becomes U2, ...).
function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0, p = (m % 3) + 1;
    const last = out.length ? out[out.length - 1] : -1;
    if (last >= 0 && ((last / 3) | 0) === f) {
      const sum = (((last % 3) + 1) + p) % 4;
      out.pop();
      if (sum !== 0) out.push(f * 3 + sum - 1);
    } else {
      out.push(m);
    }
  }
  return out;
}

// ---- whole-cube rotations: reorient the cube so another axis pair is the UD axis ----
// 3D coords of the 8 corner / 12 edge positions (x=R+, y=U+, z=F+)
const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const FNORM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const key3 = (v) => v[0] + ',' + v[1] + ',' + v[2];
const FL_POS = new Array(54), FL_FACE = new Array(54);
for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) FL_POS[CORNER_FACELET[i][n]] = CPOS[i];
for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) FL_POS[EDGE_FACELET[i][n]] = EPOS[i];
for (let f = 0; f < 6; f++) { const q = 9 * f + 4; FL_POS[q] = FNORM[f]; }
for (let q = 0; q < 54; q++) FL_FACE[q] = (q / 9) | 0;
const POS_FACE_TO_Q = new Map();
for (let q = 0; q < 54; q++) POS_FACE_TO_Q.set(key3(FL_POS[q]) + '|' + FL_FACE[q], q);
function rotMatrix(kind) {
  if (kind === 'z') return (v) => [-v[1], v[0], v[2]]; // UD axis -> RL axis
  if (kind === 'x') return (v) => [v[0], -v[2], v[1]]; // UD axis -> FB axis
  return (v) => [v[0], v[1], v[2]];
}
function rotationPerm(kind) {
  const R = rotMatrix(kind);
  const perm = new Array(54);
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) {
    const nf = R(FNORM[f]);
    faceMap[f] = FNORM.findIndex((n) => n[0] === nf[0] && n[1] === nf[1] && n[2] === nf[2]);
  }
  for (let q = 0; q < 54; q++) {
    const np = R(FL_POS[q]);
    const nf = R(FNORM[FL_FACE[q]]);
    const nface = FNORM.findIndex((n) => n[0] === nf[0] && n[1] === nf[1] && n[2] === nf[2]);
    perm[q] = POS_FACE_TO_Q.get(key3(np) + '|' + nface);
  }
  return { perm, faceMap };
}
function rotateFacelets(s, kind) {
  const { perm, faceMap } = rotationPerm(kind);
  const out = new Array(54);
  for (let q = 0; q < 54; q++) out[perm[q]] = FACES[faceMap[FACES.indexOf(s[q])]];
  return out.join('');
}
function unmapMoves(moves, kind) {
  const { faceMap } = rotationPerm(kind);
  const inv = new Array(6);
  for (let f = 0; f < 6; f++) inv[faceMap[f]] = f;
  return moves.map((m) => inv[(m / 3) | 0] * 3 + (m % 3));
}

// Solve one cube in one frame (facelet string already reoriented) -> { moves, stats }.
// The two-phase search: enumerate phase-1 solutions at the minimal depth and two
// depths deeper across several deterministic move orderings, deduplicate by the
// G1 state, then run phase 2 on the candidates in order of (phase-1 length +
// phase-2 lower bound), bounded by "must beat the current best total".
function solveFrame(facelets, bestLen, nodeCap) {
  const stats = { p1Nodes: 0, p2Nodes: 0, p1Depth: -1, candidates: 0 };
  const c = fromFacelets(facelets);
  if (!c) return { moves: null, stats };
  if (isSolvedCube(c)) return { moves: [], stats };
  const t0 = toTwist(c.co), f0 = toFlip(c.eo), s0 = toSlice(c.ep);

  let p1 = searchPhase1(t0, f0, s0, P1_SOLUTIONS_MIN, Math.min(P1_NODE_BUDGET, nodeCap));
  stats.p1Nodes += p1.nodes; stats.p1Depth = p1.depth;
  if (p1.solutions.length === 0) {
    const retry = searchPhase1(t0, f0, s0, P1_SOLUTIONS_MIN, Math.min(P1_NODE_BUDGET * 4, nodeCap - stats.p1Nodes));
    stats.p1Nodes += retry.nodes; stats.p1Depth = retry.depth;
    p1 = retry;
    if (p1.solutions.length === 0) return { moves: null, stats };
  }

  let best = null;
  const seenG1 = new Set();
  const nodesUsed = () => stats.p1Nodes + stats.p2Nodes;
  const tryCandidate = (p1moves) => {
    if (nodesUsed() > nodeCap) return false;
    const cc = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
    for (const m of p1moves) applyMove(cc.cp, cc.co, cc.ep, cc.eo, m);
    const cpI = toCP(cc.cp), epI = toEP(cc.ep), spI = toSP(cc.ep);
    const key = cpI + ',' + epI + ',' + spI;
    if (seenG1.has(key)) return false;
    seenG1.add(key);
    stats.candidates++;
    const cap = best ? best.len - 1 : (bestLen ? bestLen - 1 : 21);
    const p2max = Math.min(P2_MAX_DEPTH, cap - p1moves.length);
    let p2sol = null;
    if (p2max >= 0) {
      let p2 = searchPhase2(cpI, epI, spI, P2_NODE_BUDGET, p2max);
      stats.p2Nodes += p2.nodes;
      p2sol = p2.solution;
      if (!p2sol && p2.overBudget) {
        const retry = searchPhase2(cpI, epI, spI, P2_RETRY_BUDGET, p2max);
        stats.p2Nodes += retry.nodes;
        p2sol = retry.solution;
      }
    }
    if (!p2sol && !best) {
      let p2 = searchPhase2(cpI, epI, spI, P2_NODE_BUDGET, P2_MAX_DEPTH);
      stats.p2Nodes += p2.nodes;
      p2sol = p2.solution;
      if (!p2sol && p2.overBudget) {
        const retry = searchPhase2(cpI, epI, spI, P2_RETRY_BUDGET, P2_MAX_DEPTH);
        stats.p2Nodes += retry.nodes;
        p2sol = retry.solution;
      }
    }
    if (!p2sol) return false;
    const moves = simplify(p1moves.concat(p2sol));
    const vc = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
    for (const m of moves) applyMove(vc.cp, vc.co, vc.ep, vc.eo, m);
    if (!isSolvedCube(vc)) return false;
    if (!best || moves.length < best.len) { best = { moves, len: moves.length }; return true; }
    return false;
  };
  const tryList = (list) => {
    const scored = list.map((s) => {
      const cc = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
      for (const m of s) applyMove(cc.cp, cc.co, cc.ep, cc.eo, m);
      const cpI = toCP(cc.cp), epI = toEP(cc.ep), spI = toSP(cc.ep);
      return { moves: s, h0: Math.max(cpSlicePrun[cpI * 24 + spI], epSlicePrun[epI * 24 + spI]) };
    });
    scored.sort((a, b) => ((a.moves.length + a.h0) - (b.moves.length + b.h0)) || (a.h0 - b.h0));
    for (const s of scored) {
      if (best && best.len <= 17) return;
      if (nodesUsed() > nodeCap) return;
      // A candidate can only improve the best when its lower bound beats it.
      const cap = best ? best.len : (bestLen || 22);
      if (s.moves.length + s.h0 >= cap) continue;
      tryCandidate(s.moves);
    }
  };

  tryList(p1.solutions);
  const depths = [p1.depth];
  if (p1.depth + 1 <= P1_EXTRA_MAX_DEPTH) depths.push(p1.depth + 1);
  if (p1.depth + 2 <= P1_EXTRA_MAX_DEPTH) depths.push(p1.depth + 2);
  for (const depth of depths) {
    for (let oi = 0; oi < 8; oi++) {
      if (depth === p1.depth && oi === 0) continue;
      if (best && best.len <= 17) break;
      if (nodesUsed() > nodeCap) break;
      const minLen = depth === p1.depth ? 0 : depth;
      const extra = dfsPhase1AtDepth(t0, f0, s0, depth, P1_SOLUTIONS_PER_ORDER, Math.max(0, Math.min(P1_NODE_BUDGET, nodeCap - nodesUsed())), minLen, ORDERINGS[oi]);
      stats.p1Nodes += extra.nodes;
      tryList(extra.solutions);
    }
    if (best && best.len <= 17) break;
    if (nodesUsed() > nodeCap) break;
  }
  if (!best && p1.solutions.length > 0) {
    const p1moves = p1.solutions[0];
    const cc = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
    for (const m of p1moves) applyMove(cc.cp, cc.co, cc.ep, cc.eo, m);
    const p2 = searchPhase2(toCP(cc.cp), toEP(cc.ep), toSP(cc.ep), P2_RETRY_BUDGET, P2_MAX_DEPTH);
    stats.p2Nodes += p2.nodes;
    if (p2.solution) {
      const moves = simplify(p1moves.concat(p2.solution));
      const vc = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
      for (const m of moves) applyMove(vc.cp, vc.co, vc.ep, vc.eo, m);
      if (isSolvedCube(vc)) best = { moves, len: moves.length };
    }
  }
  return { moves: best ? best.moves : null, stats };
}

// Solve one cube (facelet string) -> { moves, stats }. Tries the cube in three
// axis frames (UD, then RL, then FB as the slice axis) and keeps the shortest
// solution found; frames after the first only run while the best is above 17.
function solveCube(facelets) {
  const stats = { p1Nodes: 0, p2Nodes: 0, p1Depth: -1, candidates: 0, frames: 0 };
  const c = fromFacelets(facelets);
  if (!c) return { moves: null, stats };
  if (isSolvedCube(c)) return { moves: [], stats };
  let best = null;
  const frames = ['I', 'z', 'x'];
  for (let fi = 0; fi < frames.length; fi++) {
    const kind = frames[fi];
    if (best && best.len <= 17) break;
    if (stats.p1Nodes + stats.p2Nodes > MAX_CUBE_NODES) break;
    const s = kind === 'I' ? facelets : rotateFacelets(facelets, kind);
    const cap = Math.min(MAX_FRAME_NODES, MAX_CUBE_NODES - (stats.p1Nodes + stats.p2Nodes));
    const r = solveFrame(s, best ? best.len : 0, cap);
    stats.p1Nodes += r.stats.p1Nodes; stats.p2Nodes += r.stats.p2Nodes;
    stats.candidates += r.stats.candidates; stats.frames++;
    if (fi === 0) stats.p1Depth = r.stats.p1Depth;
    if (!r.moves) continue;
    let moves = r.moves;
    if (kind !== 'I') moves = simplify(unmapMoves(moves, kind));
    const vc = fromFacelets(facelets);
    for (const m of moves) applyMove(vc.cp, vc.co, vc.ep, vc.eo, m);
    if (!isSolvedCube(vc)) continue; // never expected; drop an invalid frame
    if (!best || moves.length < best.len) best = { moves, len: moves.length };
  }
  return { moves: best ? best.moves : null, stats };
}

// ---- main ----
const DEBUG = process.env.MAKEFUN_DEBUG === '1';
buildMoveTables();
buildPruningTables();
if (DEBUG) {
  const unvisited = (a) => { let n = 0; for (let i = 0; i < a.length; i++) if (a[i] === 255) n++; return n; };
  console.error('tables: sliceTwist unvisited', unvisited(sliceTwistPrun), 'sliceFlip', unvisited(sliceFlipPrun),
    'cpSlice', unvisited(cpSlicePrun), 'epSlice', unvisited(epSlicePrun));
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let moves = [];
  try {
    const r = solveCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (r.moves) moves = r.moves;
    if (DEBUG) console.error(id, 'len', moves.length, JSON.stringify(r.stats));
  } catch (e) {
    if (DEBUG) console.error(id, 'ERROR', e);
    moves = [];
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
