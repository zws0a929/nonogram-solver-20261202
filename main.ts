// Nonogram solver: exact line DP + propagation + cell probing + backtracking.
// Plain JavaScript (Node 22 runs it as main.ts). Dependency-free, Node
// built-ins only. No clock, no randomness, no environment reads as a source
// of variation: every budget is counted in work (line solves), so two runs
// on the same set write byte-identical outputs.
//
// Method:
//  1. Each line (row/column) is solved exactly by a forward/backward DP over
//     block placements: the cells every feasible placement agrees on are
//     forced, and zero feasible placements is a contradiction.
//  2. A dirty-queue propagation loop re-solves only the lines whose cells
//     changed, until a fixed point, a contradiction, or a solved grid.
//     Trials change one cell, so a trial costs about two line solves.
//  3. Cell probing: every unknown cell is tried filled and empty, pass
//     after pass until a full pass moves nothing; a value that contradicts
//     is ruled out, and cells both trials agree on are set. This is what
//     cracks the mid-size puzzles, where line solving alone stalls.
//  4. When propagation and probing stall, depth-first backtracking on the
//     first unknown cell of the line with the fewest unknowns, filled
//     first. Probing repeats at nodes whose unknown count is small, where
//     it is cheap and strong.
//  5. A fixed work budget per puzzle (counted line solves) bounds the run;
//     if it runs out, the entry still answers in format with the line-solved
//     partial grid (unknowns written as '.').
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget per puzzle, counted in line solves. Deterministic: the same
// puzzle always spends the same work, so the answer never depends on how
// fast the machine is.
const WORK_BUDGET = 120000;
// Probe at nodes deeper than the root only while the unknown count is at
// most this: there probing is cheap and strong; on a wide-open grid a probe
// pass costs a lot and settles almost nothing.
const PROBE_UNKNOWN_MAX = 2000;

/** Parse puzzle.txt: {width, height, rows, cols}; null when unreadable. */
function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  if (lines.length === 0) return null;
  const dims = lines[0].split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  if (!Number.isFinite(width) || !Number.isFinite(height) || width <= 0 || height <= 0) return null;
  const clue = (l) => (l === undefined || l === '0' ? [] : l.split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

class Solver {
  constructor(p) {
    this.W = p.width;
    this.H = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    this.maxL = Math.max(p.width, p.height);
    let maxK = 0;
    for (const c of p.rows) if (c.length > maxK) maxK = c.length;
    for (const c of p.cols) if (c.length > maxK) maxK = c.length;
    this.maxK = maxK;
    const W1 = this.maxL + 1;
    // Reusable scratch: fwd/bwd feasibility tables, placement counts
    // (integer and float), prefix sums, fill-coverage difference array.
    this.fwd = new Uint8Array((maxK + 1) * W1);
    this.bwd = new Uint8Array((maxK + 1) * W1);
    this.cnt = new Int32Array((maxK + 1) * W1);
    this.prefF = new Int32Array(W1);
    this.prefE = new Int32Array(W1);
    this.fillMark = new Int32Array(W1);
    this.canEmpty = new Uint8Array(this.maxL);
    this.rowBuf = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.rowOut = new Int8Array(this.W);
    this.colOut = new Int8Array(this.H);
    this.tdr = new Uint8Array(this.H);
    this.tdc = new Uint8Array(this.W);
    this.changed = [];
    this.work = 0;
    this.nodes = 0;
    this.lastUnknown = 0;
  }

  /** Prefix sums of FILLED / EMPTY over line[0..L). */
  prefix(line, L) {
    const prefF = this.prefF;
    const prefE = this.prefE;
    prefF[0] = 0;
    prefE[0] = 0;
    for (let i = 0; i < L; i++) {
      prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
      prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    }
  }

  /**
   * Fill the fwd/bwd feasibility tables for `line` against `clue`.
   * fwd[j][i]: blocks 0..j-1 fit inside [0, i). bwd[j][i]: blocks j..k-1 fit
   * inside [i, L). Returns false when no placement fits at all.
   */
  lineTables(line, clue, L) {
    const k = clue.length;
    const W1 = L + 1;
    const fwd = this.fwd;
    const bwd = this.bwd;
    this.prefix(line, L);
    const prefF = this.prefF;
    const prefE = this.prefE;
    const noF = (a, b) => prefF[b] - prefF[a] === 0;
    const noE = (a, b) => prefE[b] - prefE[a] === 0;
    for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      fwd[base] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
        else {
          const s = i - len;
          if (s >= 0 && noE(s, i)) {
            if (j === 1) {
              if (fwd[s] === 1) ok = 1;
            } else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
          }
        }
        fwd[base + i] = ok;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    const kb = k * W1;
    for (let i = 0; i <= L; i++) bwd[kb + i] = noF(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      const next = (j + 1) * W1;
      bwd[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
        else {
          const e = i + len;
          if (e <= L && noE(i, e)) {
            if (j === k - 1) {
              if (bwd[kb + e] === 1) ok = 1;
            } else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
          }
        }
        bwd[base + i] = ok;
      }
    }
    return true;
  }

  /**
   * Solve one line exactly: write the cells every feasible placement agrees
   * on into `out` (known cells copied through). Returns false on
   * contradiction (no placement fits, or some cell fits in no placement).
   */
  solveLine(line, clue, out, L) {
    this.work++;
    if (!this.lineTables(line, clue, L)) return false;
    const k = clue.length;
    const W1 = L + 1;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const prefE = this.prefE;
    const canEmpty = this.canEmpty;
    const fillMark = this.fillMark;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      let e = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) {
          e = 1;
          break;
        }
      }
      canEmpty[c] = e;
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (prefE[s + len] - prefE[s] !== 0) continue;
        let left;
        if (j === 0) left = fwd[s] === 1;
        else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = bwd[k * W1 + e] === 1;
        else right = e < L && line[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      if (line[c] !== UNKNOWN) {
        out[c] = line[c];
        continue;
      }
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  /** Number of feasible placements of `line` against `clue`, capped at cap+1. */

  /**
   * Enumerate the feasible placements of `line` against `clue` (at most
   * `cap`), each as an Int8Array of FILLED/EMPTY. Returns [] when none fit.
   */

  /**
   * Fill the forward/backward placement-count tables for `line` vs `clue`
   * (fc[j][i]: ways blocks 0..j-1 fit in [0, i); bc[j][i]: ways blocks
   * j..k-1 fit in [i, L)), capped at 1e15. Returns the total count, or 0.
   */

  /**
   * Sample one feasible placement of `line` vs `clue`, uniformly among all
   * feasible placements (consistent with the line's known cells). `rng` is
   * a function returning [0, 1). Returns null when no placement fits.
   * Deterministic given the rng stream.
   */

  /**
   * Per-cell fill fractions for `line` against `clue`: fraction[c] is the
   * share of feasible placements that fill cell c. Returns null when no
   * placement fits. Counts are capped at 1e15 (fractions stay meaningful).
   */

  /** The clues of one solved line (FILLED = 1), for verification. */
  static lineClue(cells, L) {
    const out = [];
    let run = 0;
    for (let i = 0; i < L; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  }

  static sameClue(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }

  /** Whether a full grid satisfies every clue. */
  verify(grid) {
    const W = this.W;
    const H = this.H;
    for (let y = 0; y < H; y++) {
      if (!Solver.sameClue(Solver.lineClue(grid.subarray(y * W, (y + 1) * W), W), this.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) this.colBuf[y] = grid[y * W + x];
      if (!Solver.sameClue(Solver.lineClue(this.colBuf, H), this.cols[x])) return false;
    }
    return true;
  }

  /**
   * Propagate `grid` in place. dirtyR/dirtyC flag the lines to (re-)solve
   * first (null = all lines); every line whose cells change dirties its
   * crossing lines. Returns 'solved' | 'stuck' | 'contradiction'. Full lines
   * are solved too, so a full-but-wrong line is caught here. The indices
   * this propagate changed are left in this.changed.
   */
  propagate(grid, dirtyR = null, dirtyC = null) {
    const W = this.W;
    const H = this.H;
    this.changed.length = 0;
    const rowQ = [];
    const colQ = [];
    const inRQ = new Uint8Array(H);
    const inCQ = new Uint8Array(W);
    for (let y = 0; y < H; y++) {
      if (dirtyR === null || dirtyR[y] === 1) {
        rowQ.push(y);
        inRQ[y] = 1;
      }
    }
    for (let x = 0; x < W; x++) {
      if (dirtyC === null || dirtyC[x] === 1) {
        colQ.push(x);
        inCQ[x] = 1;
      }
    }
    let rq = 0;
    let cq = 0;
    while (rq < rowQ.length || cq < colQ.length) {
      while (rq < rowQ.length) {
        const y = rowQ[rq++];
        inRQ[y] = 0;
        const base = y * W;
        if (!this.solveLine(grid.subarray(base, base + W), this.rows[y], this.rowOut, W)) {
          return 'contradiction';
        }
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== grid[base + x]) {
            grid[base + x] = this.rowOut[x];
            this.changed.push(base + x);
            if (!inCQ[x]) {
              inCQ[x] = 1;
              colQ.push(x);
            }
          }
        }
      }
      while (cq < colQ.length) {
        const x = colQ[cq++];
        inCQ[x] = 0;
        for (let y = 0; y < H; y++) this.colBuf[y] = grid[y * W + x];
        if (!this.solveLine(this.colBuf, this.cols[x], this.colOut, H)) {
          return 'contradiction';
        }
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== grid[y * W + x]) {
            grid[y * W + x] = this.colOut[y];
            this.changed.push(y * W + x);
            if (!inRQ[y]) {
              inRQ[y] = 1;
              rowQ.push(y);
            }
          }
        }
      }
    }
    let unknowns = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns++;
    this.lastUnknown = unknowns;
    if (unknowns > 0) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  /** Line-solve only, from scratch: the partial grid used on budget-out. */
  bestEffort() {
    const grid = new Int8Array(this.W * this.H);
    this.propagate(grid);
    return grid;
  }

  /**
   * Trial: copy `grid`, set `cell` to `value`, propagate from that cell's
   * row and column only. Returns {grid, status}.
   */
  trial(grid, cell, value) {
    const W = this.W;
    const g = grid.slice();
    g[cell] = value;
    const tdr = this.tdr;
    const tdc = this.tdc;
    tdr.fill(0);
    tdc.fill(0);
    tdr[(cell / W) | 0] = 1;
    tdc[cell % W] = 1;
    const status = this.propagate(g, tdr, tdc);
    return { grid: g, status };
  }

  /** Propagate `grid` after the given cells changed (their rows/columns). */
  propagateFrom(grid, cells) {
    const W = this.W;
    const tdr = this.tdr;
    const tdc = this.tdc;
    tdr.fill(0);
    tdc.fill(0);
    for (const cell of cells) {
      tdr[(cell / W) | 0] = 1;
      tdc[cell % W] = 1;
    }
    return this.propagate(grid, tdr, tdc);
  }

  /**
   * Cell probing: every unknown cell tried filled and empty, pass after
   * pass until a full pass moves nothing. A value that contradicts is ruled
   * out; cells both trials agree on are set. Returns 'solved' (grid now
   * holds a solution), 'contradiction', 'moved', or 'stuck'. Work is
   * bounded by WORK_BUDGET.
   */
  probe(grid) {
    const W = this.W;
    let anyMoved = false;
    for (;;) {
      let moved = false;
      const unknowns = [];
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
      for (const cell of unknowns) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > WORK_BUDGET) return anyMoved || moved ? 'moved' : 'stuck';
        const a = this.trial(grid, cell, FILLED);
        const changedA = this.changed.slice();
        const b = this.trial(grid, cell, EMPTY);
        const changedB = this.changed.slice();
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid[cell] = EMPTY;
          const st = this.propagateFrom(grid, [cell]);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          moved = true;
          continue;
        }
        if (b.status === 'contradiction') {
          grid[cell] = FILLED;
          const st = this.propagateFrom(grid, [cell]);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          moved = true;
          continue;
        }
        // Both trials stalled: keep the cells they agree on.
        const agreed = [];
        const seen = new Set();
        for (const i of changedA) seen.add(i);
        for (const i of changedB) seen.add(i);
        for (const i of seen) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            agreed.push(i);
          }
        }
        if (agreed.length > 0) {
          const st = this.propagateFrom(grid, agreed);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          moved = true;
        }
      }
      anyMoved = anyMoved || moved;
      if (!moved) break;
    }
    return anyMoved ? 'moved' : 'stuck';
  }

  /** Read one line's current cells into a fresh array. */

  /** Write a placement (FILLED/EMPTY per cell) into one line of `grid`. */

  /**
   * The line with the fewest feasible placements (rows and columns both),
   * among lines that still have unknown cells. Returns null when no line
   * has unknowns. {isRow, idx, count, unknowns}.
   */

  /**
   * The most informative unknown cell: the one whose fill fraction (row and
   * column averaged) is nearest one half. Returns {cell, value} with value
   * the majority value to try first, or null when nothing is unknown.
   */

  /** The unknown cell to branch on: the first unknown cell of the line with
   * the fewest unknown cells (rows and columns both). Cheap: one scan. */
  branchCell(grid) {
    const W = this.W;
    const H = this.H;
    let best = -1;
    let bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      const base = y * W;
      for (let x = 0; x < W; x++) {
        if (grid[base + x] === UNKNOWN) {
          n++;
          if (first < 0) first = base + x;
        }
      }
      if (n > 0 && n < bestN) {
        bestN = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestN) {
        bestN = n;
        best = first;
      }
    }
    return best;
  }

  /** Depth-first search for a solution; returns the solved grid or null.
   * dirtyR/dirtyC flag the lines that changed versus the parent's fixed
   * point (null = all lines, at the root). Probing runs at the root and
   * at nodes whose unknown count is small (where it is cheap and strong);
   * on wide-open grids it is skipped, since a probe pass there costs a
   * lot and settles almost nothing. */
  search(grid, depth, dirtyR = null, dirtyC = null) {
    this.nodes++;
    if (this.work > WORK_BUDGET) return null;
    const st = this.propagate(grid, dirtyR, dirtyC);
    if (st === 'solved') return grid;
    if (st === 'contradiction') return null;
    if ((depth === 0 && this.lastUnknown <= 3000) || (depth > 0 && this.lastUnknown <= PROBE_UNKNOWN_MAX)) {
      const pr = this.probe(grid);
      if (pr === 'solved') return grid;
      if (pr === 'contradiction') return null;
      // Probe leaves the grid fully propagated after every change it makes.
    }
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(this.H);
      const dc = new Uint8Array(this.W);
      dr[(cell / this.W) | 0] = 1;
      dc[cell % this.W] = 1;
      const r = this.search(g, depth + 1, dr, dc);
      if (r !== null) return r;
      if (this.work > WORK_BUDGET) return null;
    }
    return null;
  }

  /** Solve the puzzle; null only when the work budget runs out. */
  solve() {
    const grid = new Int8Array(this.W * this.H);
    return this.search(grid, 0);
  }
}

/** Render a grid (UNKNOWN written as '.') as solution.txt text. */
function gridText(grid, width, height) {
  const lines = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    const base = y * width;
    for (let x = 0; x < width; x++) row += grid[base + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let puzzle = null;
  try {
    puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    puzzle = null;
  }
  if (puzzle === null) continue;
  const solver = new Solver(puzzle);
  let grid = solver.solve();
  if (grid === null) grid = solver.bestEffort();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(grid, puzzle.width, puzzle.height), { mode: 0o644 });
}
