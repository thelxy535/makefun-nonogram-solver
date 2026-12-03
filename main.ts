// Nonogram solver: exact line solving (forward/backward DP) + probing +
// depth-first search branching on whole line placements.
//
// Written from scratch for make.fun's nonogram-solver-01 bounty. The line
// solver uses the standard forward/backward feasibility DP over block
// placements; the search, probing and budgeting are my own design.
//
// Determinism: every budget is counted in work units (line solves), never
// in wall-clock time, so two runs write byte-identical outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

/** Work budget, counted in line solves so the run is deterministic. */
interface Budget {
  used: number;
  limit: number;
}

function spendLine(b: Budget): boolean {
  if (b.used >= b.limit) return false;
  b.used += 1;
  return true;
}

// ---------------------------------------------------------------------------
// Line solving
// ---------------------------------------------------------------------------

const DEBUG = process.env.NONO_DEBUG === '1';
/** Run statistics, printed per puzzle when NONO_DEBUG=1. */
const STATS = { nodes: 0, probeTrials: 0, lineSolves: 0 };

/**
 * Solve one line exactly: `line` holds UNKNOWN/FILLED/EMPTY per cell and
 * `clue` the block lengths. Writes every cell all consistent placements
 * agree on into `out` (UNKNOWN where they disagree). Returns false when no
 * placement of the blocks fits the known cells (a contradiction).
 *
 * Scratch buffers are reused across calls (single-threaded, no reentrancy)
 * so a line solve allocates nothing.
 */
const SCRATCH = {
  emptyBefore: new Int32Array(128),
  filledBefore: new Int32Array(128),
  fwd: new Uint8Array(64 * 128),
  bwd: new Uint8Array(64 * 130),
  canEmpty: new Uint8Array(128),
  mark: new Int32Array(129),
};

function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  STATS.lineSolves++;
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, fwd, bwd, canEmpty, mark } = SCRATCH;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a: number, b: number): boolean => filledBefore[b] - filledBefore[a] === 0;

  // fwd[j * W1 + i]: the first j blocks fit inside cells [0, i).
  // NOTE: the scratch buffers are reused, so every cell this DP reads
  // must be written below, including the boundary column fwd[j][0] = 0
  // for j >= 1 (no blocks fit in an empty prefix with blocks left).
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  // bwd[j * W2 + i]: blocks j..k-1 fit inside cells [i, L).
  // Boundary cells bwd[j][L] and bwd[j][L+1] are 0 for j < k (blocks
  // remain but no cells are left); they are read by the skip transition.
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) {
    bwd[j * W2 + L] = 0;
    bwd[j * W2 + L + 1] = 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // A cell can be empty when some split of the blocks leaves it out.
  // canEmpty is shared scratch: zero it first, it is only ever set to 1.
  for (let c = 0; c < L; c++) canEmpty[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // A cell can be filled when some block placement covers it (difference
  // array over all feasible placements).
  for (let i = 0; i <= L; i++) mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left =
        j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s] += 1;
      mark[e] -= 1;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const canFill = run > 0;
    const canE = canEmpty[c] === 1;
    if (!canFill && !canE) return false;
    if (line[c] !== UNKNOWN) {
      out[c] = line[c];
      continue;
    }
    out[c] = canFill && canE ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

/** Whether a fully known grid satisfies every row and column clue. */
function verifyGrid(p: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = p;
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  const clueOf = (cells: Int8Array): number[] => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const row = new Int8Array(W);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) row[x] = grid[y * W + x];
    if (!same(clueOf(row), p.rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(clueOf(col), p.cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation
// ---------------------------------------------------------------------------

type PropStatus = 'solved' | 'stuck' | 'contradiction';

/**
 * Line-solve every dirty row and column until nothing moves. Mutates `grid`.
 * 'solved' only when no cell is unknown and the whole grid verifies.
 */
function propagate(
  p: Puzzle,
  grid: Int8Array,
  budget: Budget,
  dirtyRows?: Uint8Array,
  dirtyCols?: Uint8Array,
): PropStatus {
  const { width: W, height: H } = p;
  // Dirty flags: only the lines that changed since the last fixpoint need
  // re-solving (a trial only dirties its own row and column). Without
  // them, every line starts dirty.
  const rowDirty = dirtyRows ? dirtyRows.slice() : new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ? dirtyCols.slice() : new Uint8Array(W).fill(1);
  const line = new Int8Array(Math.max(W, H));
  const out = new Int8Array(Math.max(W, H));
  let changed = true;
  while (changed) {
    changed = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x];
        if (line[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (!spendLine(budget)) return 'stuck';
      if (!solveLine(line.subarray(0, W), p.rows[y], out)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (out[x] !== UNKNOWN && out[x] !== grid[y * W + x]) {
          grid[y * W + x] = out[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (!spendLine(budget)) return 'stuck';
      if (!solveLine(line.subarray(0, H), p.cols[x], out)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (out[y] !== UNKNOWN && out[y] !== grid[y * W + x]) {
          grid[y * W + x] = out[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verifyGrid(p, grid) ? 'solved' : 'contradiction';
}

// ---------------------------------------------------------------------------
// Placement counting and enumeration (for branching)
// ---------------------------------------------------------------------------

/** Number of placements of the blocks consistent with the known cells, capped at cap + 1. */
const COUNT_SCRATCH = new Float64Array(64 * 128);
const COUNT_PREFIX = { emptyBefore: new Int32Array(128), filledBefore: new Int32Array(128) };
function countPlacements(line: Int8Array, clue: number[], cap: number): number {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore } = COUNT_PREFIX;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a: number, b: number): boolean => filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  const cnt = COUNT_SCRATCH;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  // Boundary column: no blocks fit in an empty prefix with blocks left.
  // The scratch is reused, so write the zeroes explicitly.
  for (let j = 1; j <= k; j++) cnt[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[k * W1 + L];
}

/** All placements of the blocks consistent with the known cells, at most cap of them, in fixed order. */
function enumeratePlacements(line: Int8Array, clue: number[], cap: number): Int8Array[] {
  const L = line.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j: number, pos: number): void => {
    if (out.length >= cap) return;
    if (j === clue.length) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    let minAfter = 0;
    for (let t = j + 1; t < clue.length; t++) minAfter += clue[t] + 1;
    for (let s = pos; s + len + minAfter <= L; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) {
        if (line[i] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      for (let i = s; i < s + len; i++) {
        if (line[i] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (j < clue.length - 1 && (s + len >= L || line[s + len] === FILLED)) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

interface BranchLine {
  isRow: boolean;
  index: number;
  count: number;
  unknowns: number;
  line: Int8Array;
  clue: number[];
}

/** The line with the fewest consistent placements (over 1), i.e. the most constrained line.
 * Placement counts are only computed for the few lines with the fewest
 * unknown cells (cheap to find), which keeps branch selection fast. */
function chooseBranchLine(p: Puzzle, grid: Int8Array): BranchLine | null {
  const { width: W, height: H } = p;
  const line = new Int8Array(Math.max(W, H));
  // Rank lines by unknown count; keep the three smallest.
  const cands: { isRow: boolean; index: number; unknowns: number }[] = [];
  const rank = (isRow: boolean, index: number, len: number): void => {
    let unknowns = 0;
    for (let i = 0; i < len; i++) if (line[i] === UNKNOWN) unknowns++;
    if (unknowns === 0) return;
    cands.push({ isRow, index, unknowns });
    cands.sort((a, b) => a.unknowns - b.unknowns);
    if (cands.length > 3) cands.pop();
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
    rank(true, y, W);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
    rank(false, x, H);
  }
  let best: BranchLine | null = null;
  for (const c of cands) {
    const len = c.isRow ? W : H;
    const clue = c.isRow ? p.rows[c.index] : p.cols[c.index];
    for (let i = 0; i < len; i++) {
      line[i] = c.isRow ? grid[c.index * W + i] : grid[i * W + c.index];
    }
    const count = countPlacements(line.subarray(0, len), clue, 128);
    if (count <= 1) continue;
    if (best === null || count < best.count || (count === best.count && c.unknowns < best.unknowns)) {
      best = { isRow: c.isRow, index: c.index, count, unknowns: c.unknowns, line: line.slice(0, len), clue };
    }
  }
  return best;
}

function writeLine(grid: Int8Array, p: Puzzle, branch: BranchLine, placement: Int8Array): void {
  const { width: W } = p;
  if (branch.isRow) {
    for (let x = 0; x < placement.length; x++) grid[branch.index * W + x] = placement[x];
  } else {
    for (let y = 0; y < placement.length; y++) grid[y * W + branch.index] = placement[y];
  }
}

interface ProbeResult {
  solved: Int8Array | null;
  /** Best cell to branch on (grid index), or -1 when probing found none. */
  cell: number;
  /** Value to try first at `cell`. */
  value: number;
}

function countUnknown(grid: Int8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// Probing: sweep every unknown cell, try both values; a value that
// contradicts fixes the cell the other way, and a cell whose two trials both
// determine a lot is the best one to branch on. A sweep that forces almost
// nothing after a few hundred trials is abandoned early: on puzzles where
// probing cannot move anything (the big random ones) the trials would
// otherwise eat the whole budget. Runs at every node, with a trial cap
// that shrinks with depth.
// ---------------------------------------------------------------------------

function probe(p: Puzzle, grid: Int8Array, budget: Budget, depth: number): ProbeResult {
  const none: ProbeResult = { solved: null, cell: -1, value: FILLED };
  const maxTrials = depth === 0 ? 40000 : depth === 1 ? 2000 : depth === 2 ? 600 : 128;
  // How many consecutive cells may be probed without forcing anything
  // before the sweep is abandoned: forcing cells are sparse (in the
  // practice set the first one can sit ~900 cells in), so this window
  // must be generous at the root and tighter deeper in the search.
  const abortWindow = depth === 0 ? 1200 : depth === 1 ? 400 : depth === 2 ? 200 : 100;
  let trials = 0;
  const baseUnknown = countUnknown(grid);
  let bestCell = -1;
  let bestValue = FILLED;
  let bestScore = -1;
  for (let sweep = 0; sweep < 10; sweep++) {
    if (budget.used >= budget.limit || trials >= maxTrials) break;
    let forced = 0;
    let sinceForced = 0;
    let productive = true;
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNKNOWN) continue;
      if (trials >= maxTrials || budget.used >= budget.limit) break;
      // Trial both values. A trial that contradicts proves the cell the
      // other way -- and the surviving trial's whole propagated grid is
      // then sound to adopt. When neither contradicts, every cell the two
      // trials agree on is forced in every solution (their intersection).
      // Each forced step is re-propagated at once, so the new information
      // cascades into the trials that follow (this cascade is what makes
      // probing collapse probe-friendly puzzles).
      const tr = (idx / p.width) | 0;
      const tc = idx % p.width;
      const dr = new Uint8Array(p.height);
      const dc = new Uint8Array(p.width);
      dr[tr] = 1;
      dc[tc] = 1;
      STATS.probeTrials++;
      trials++;
      const trialA = grid.slice();
      trialA[idx] = FILLED;
      const stA = propagate(p, trialA, budget, dr, dc);
      if (stA === 'solved') return { solved: trialA, cell: -1, value: FILLED };
      STATS.probeTrials++;
      trials++;
      const trialB = grid.slice();
      trialB[idx] = EMPTY;
      const stB = propagate(p, trialB, budget, dr, dc);
      if (stB === 'solved') return { solved: trialB, cell: -1, value: FILLED };
      if (budget.used >= budget.limit) return none;
      if (stA === 'contradiction' && stB === 'contradiction') return none;
      // Adopt a surviving trial's grid and re-propagate it at once.
      const adopt = (src: Int8Array): ProbeResult | null => {
        const ar = new Uint8Array(p.height);
        const ac = new Uint8Array(p.width);
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && src[i] !== UNKNOWN) {
            ar[(i / p.width) | 0] = 1;
            ac[i % p.width] = 1;
          }
        }
        grid.set(src);
        forced++;
        sinceForced = 0;
        const st = propagate(p, grid, budget, ar, ac);
        if (st === 'solved') return { solved: grid, cell: -1, value: FILLED };
        if (st === 'contradiction') return none;
        return null;
      };
      if (stA === 'contradiction') {
        const r = adopt(trialB);
        if (r !== null) return r;
        continue;
      }
      if (stB === 'contradiction') {
        const r = adopt(trialA);
        if (r !== null) return r;
        continue;
      }
      const detA = baseUnknown - countUnknown(trialA);
      const detB = baseUnknown - countUnknown(trialB);
      const score = Math.min(detA, detB);
      const first = detA >= detB ? FILLED : EMPTY;
      if (score > bestScore) {
        bestScore = score;
        bestCell = idx;
        bestValue = first;
      }
      const ir = new Uint8Array(p.height);
      const ic = new Uint8Array(p.width);
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trialA[i] !== UNKNOWN && trialA[i] === trialB[i]) {
          grid[i] = trialA[i];
          ir[(i / p.width) | 0] = 1;
          ic[i % p.width] = 1;
          changed = true;
        }
      }
      if (changed) {
        forced++;
        sinceForced = 0;
        const st = propagate(p, grid, budget, ir, ic);
        if (st === 'solved') return { solved: grid, cell: -1, value: FILLED };
        if (st === 'contradiction') return none;
      } else {
        sinceForced++;
        // A long unproductive stretch means probing cannot move this
        // puzzle: stop the sweep and save the budget for search.
        if (sinceForced > abortWindow && forced < 3) {
          productive = false;
          break;
        }
      }
    }
    if (!productive) break;
    if (forced === 0) break;
    const st = propagate(p, grid, budget);
    if (st === 'solved') return { solved: grid, cell: -1, value: FILLED };
    if (st === 'contradiction' || budget.used >= budget.limit) return none;
  }
  return bestCell < 0 ? none : { solved: null, cell: bestCell, value: bestValue };
}

// ---------------------------------------------------------------------------
// Depth-first search
// ---------------------------------------------------------------------------

const MAX_PLACEMENT_BRANCH = 64;

function dfs(p: Puzzle, grid: Int8Array, budget: Budget, depth: number): Int8Array | null {
  STATS.nodes++;
  const st = propagate(p, grid, budget);
  if (st === 'solved') return grid;
  if (st === 'contradiction' || budget.used >= budget.limit) return null;

  // Probe at every node: it fixes cells outright and picks the best cell
  // to branch on. Re-propagate after any forced assignment.
  const pr = probe(p, grid, budget, depth);
  if (pr.solved) return pr.solved;
  if (budget.used >= budget.limit) return null;
  const st2 = propagate(p, grid, budget);
  if (st2 === 'solved') return grid;
  if (st2 === 'contradiction' || budget.used >= budget.limit) return null;

  // Branch on the probed cell first (the trials already showed it is the
  // most informative one); fall back to placement branching when the most
  // constrained line has only a handful of placements.
  if (pr.cell >= 0) {
    const other = pr.value === FILLED ? EMPTY : FILLED;
    for (const v of [pr.value, other]) {
      const g2 = grid.slice();
      g2[pr.cell] = v;
      const res = dfs(p, g2, budget, depth + 1);
      if (res) return res;
      if (budget.used >= budget.limit) return null;
    }
    return null;
  }

  const branch = chooseBranchLine(p, grid);
  if (branch === null) return null;

  if (branch.count <= MAX_PLACEMENT_BRANCH) {
    const placements = enumeratePlacements(branch.line, branch.clue, MAX_PLACEMENT_BRANCH);
    for (const pl of placements) {
      const g2 = grid.slice();
      writeLine(g2, p, branch, pl);
      const res = dfs(p, g2, budget, depth + 1);
      if (res) return res;
      if (budget.used >= budget.limit) return null;
    }
    return null;
  }

  // Fallback: branch on one cell of the most constrained line, majority
  // value (by density) first.
  let cell = -1;
  for (let i = 0; i < branch.line.length; i++) {
    if (branch.line[i] === UNKNOWN) {
      cell = i;
      break;
    }
  }
  if (cell < 0) return null;
  const idx = branch.isRow ? branch.index * p.width + cell : cell * p.width + branch.index;
  const density = branch.clue.reduce((a, b) => a + b, 0) / branch.line.length;
  const order: number[] = density >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const g2 = grid.slice();
    g2[idx] = v;
    const res = dfs(p, g2, budget, depth + 1);
    if (res) return res;
    if (budget.used >= budget.limit) return null;
  }
  return null;
}

/** Solve one puzzle within its work budget; returns a full grid or null when the budget ran out. */
function solvePuzzle(p: Puzzle, budget: Budget): Int8Array | null {
  const grid = new Int8Array(p.width * p.height);
  const res = dfs(p, grid, budget, 0);
  if (res && verifyGrid(p, res)) return res;
  return null;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').filter((l) => l.trim().length > 0);
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clueOf = (s: string): number[] => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height!; y++) rows.push(clueOf(lines[1 + y]!));
  for (let x = 0; x < width!; x++) cols.push(clueOf(lines[1 + height! + x]!));
  return { width: width!, height: height!, rows, cols };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Global ceiling on line solves for the whole set: the 60 s wall is a
// hard fail for the entire run, so the set must finish well inside it
// even on a machine ~2x slower than this one (950k line solves is ~22 s
// here). Puzzles are processed smallest-first, so a starved large
// puzzle just answers all-empty (valid format, 0 points) instead of
// risking the whole run. Per-puzzle caps keep one hard puzzle from
// eating the budget of the puzzles after it.
const GLOBAL_LIMIT = 950_000;
let globalUsed = 0;

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cells = puzzle.width * puzzle.height;
  const perCap = cells < 1000 ? 120_000 : cells < 2500 ? 200_000 : 150_000;
  const remaining = GLOBAL_LIMIT - globalUsed;
  const limit = remaining <= 0 ? 0 : Math.min(perCap, remaining);
  const budget: Budget = { used: 0, limit };
  const solved = limit > 0 ? solvePuzzle(puzzle, budget) : null;
  globalUsed += budget.used;
  if (DEBUG) {
    console.error(
      `${id} ${puzzle.width}x${puzzle.height} solved=${solved !== null} lines=${budget.used} nodes=${STATS.nodes} probes=${STATS.probeTrials} lineSolves=${STATS.lineSolves}`,
    );
    STATS.nodes = 0;
    STATS.probeTrials = 0;
    STATS.lineSolves = 0;
  }
  const grid = solved ?? new Int8Array(cells);
  const lines: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
