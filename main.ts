// Nonogram solver v3: DP line solver + propagation + probing + probability DFS.
// Deterministic: all budgets by work counts, never wall clock.

const CAP = 1e12;

function lineInfo(line, clue) {
  const L = line.length, k = clue.length;
  const emptyBefore = new Int32Array(L + 1), filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i+1] = emptyBefore[i] + (line[i] === 2 ? 1 : 0);
    filledBefore[i+1] = filledBefore[i] + (line[i] === 1 ? 1 : 0);
  }
  const noEmpty = (a,b) => emptyBefore[b]-emptyBefore[a] === 0;
  const noFilled = (a,b) => filledBefore[b]-filledBefore[a] === 0;
  const W1 = L + 1;
  const fwd = new Float64Array((k+1)*W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0,i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j-1];
    for (let i = 1; i <= L; i++) {
      let v = (fwd[j*W1+i-1] > 0 && line[i-1] !== 1) ? fwd[j*W1+i-1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let base = 0;
        if (j === 1) base = fwd[s];
        else if (s >= 1 && line[s-1] !== 1) base = fwd[(j-1)*W1+s-1];
        v += base;
      }
      fwd[j*W1+i] = Math.min(v, CAP);
    }
  }
  const total = fwd[k*W1+L];
  if (total === 0) return { ok: false, total: 0 };
  const W2 = L + 2;
  const bwd = new Float64Array((k+1)*W2);
  for (let i = 0; i <= L; i++) bwd[k*W2+i] = noFilled(i,L) ? 1 : 0;
  for (let j = k-1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L-1; i >= 0; i--) {
      let v = (line[i] !== 1 && bwd[j*W2+i+1] > 0) ? bwd[j*W2+i+1] : 0;
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        let base = 0;
        if (j === k-1) base = bwd[k*W2+e];
        else if (e < L && line[e] !== 1) base = bwd[(j+1)*W2+e+1];
        v += base;
      }
      bwd[j*W2+i] = Math.min(v, CAP);
    }
  }
  const fillCnt = new Float64Array(L);
  const canEmpty = new Uint8Array(L);
  const diff = new Float64Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] : (s >= 1 && line[s-1] !== 1 ? fwd[j*W1+s-1] : 0);
      if (!left) continue;
      const e = s + len;
      const right = j === k-1 ? bwd[k*W2+e] : (e < L && line[e] !== 1 ? bwd[(j+1)*W2+e+1] : 0);
      if (!right) continue;
      const w = Math.min(left * right, CAP);
      diff[s] += w; diff[e] -= w;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    fillCnt[c] = line[c] === 1 ? total : Math.min(run, CAP);
    if (line[c] !== 1) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j*W1+c] > 0 && bwd[j*W2+c+1] > 0) { canEmpty[c] = 1; break; }
      }
    }
  }
  return { ok: true, total, fillCnt, canEmpty };
}

function solveLineInto(line, clue, out, info) {
  if (!info.ok) return false;
  for (let c = 0; c < line.length; c++) {
    if (line[c] === 1) { out[c] = 1; continue; }
    const f = info.fillCnt[c];
    const e = info.canEmpty[c] === 1;
    if (f === 0 && !e) return false;
    if (f >= info.total && !e) out[c] = 1;
    else if (f === 0) out[c] = 2;
    else out[c] = 0;
  }
  return true;
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1+height).map(clue);
  const cols = lines.slice(1+height, 1+height+width).map(clue);
  return { width, height, rows, cols };
}

function propagate(p, grid, work, dirtyRows = null, dirtyCols = null) {
  const { width: W, height: H } = p;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W), rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H), colOut = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) { rowBuf[x] = grid[y*W+x]; if (rowBuf[x] === 0) unknown++; }
      if (unknown === 0) continue;
      work.n++;
      const info = lineInfo(rowBuf, p.rows[y]);
      if (!info.ok) return 'contradiction';
      if (!solveLineInto(rowBuf, p.rows[y], rowOut, info)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) { grid[y*W+x] = rowOut[x]; colDirty[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) { colBuf[y] = grid[y*W+x]; if (colBuf[y] === 0) unknown++; }
      if (unknown === 0) continue;
      work.n++;
      const info = lineInfo(colBuf, p.cols[x]);
      if (!info.ok) return 'contradiction';
      if (!solveLineInto(colBuf, p.cols[x], colOut, info)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) { grid[y*W+x] = colOut[y]; rowDirty[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === 0) return 'stuck';
  return 'solved';
}

function verify(p, grid) {
  const { width: W, height: H } = p;
  const clueOf = (cells) => { const out=[]; let run=0; for (const c of cells){ if(c===1) run++; else if(run>0){out.push(run);run=0;} } if(run>0) out.push(run); return out; };
  const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  for (let y=0;y<H;y++) if(!same(clueOf(grid.subarray(y*W,(y+1)*W)),p.rows[y])) return false;
  for (let x=0;x<W;x++){ const col=[]; for(let y=0;y<H;y++) col.push(grid[y*W+x]); if(!same(clueOf(col),p.cols[x])) return false; }
  return true;
}

function probe(p, grid, maxCells, work) {
  const { width: W, height: H } = p;
  let st = propagate(p, grid, work);
  if (st !== 'stuck') return st;
  for (let pass = 0; pass < 100; pass++) {
    let moved = false;
    let probed = 0;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== 0) continue;
      if (maxCells && probed >= maxCells) break;
      probed++;
      const y = (cell / W) | 0, x = cell % W;
      const gA = grid.slice(); gA[cell] = 1;
      const drA = new Uint8Array(H); drA[y] = 1;
      const dcA = new Uint8Array(W); dcA[x] = 1;
      const wA = { n: 0 }; const sA = propagate(p, gA, wA, drA, dcA); work.n += wA.n;
      if (sA === 'solved') { grid.set(gA); return 'solved'; }
      const gB = grid.slice(); gB[cell] = 2;
      const drB = new Uint8Array(H); drB[y] = 1;
      const dcB = new Uint8Array(W); dcB[x] = 1;
      const wB = { n: 0 }; const sB = propagate(p, gB, wB, drB, dcB); work.n += wB.n;
      if (sB === 'solved' && sA === 'contradiction') { grid.set(gB); return 'solved'; }
      if (sA === 'contradiction' && sB === 'contradiction') return 'contradiction';
      let changed = false;
      if (sA === 'contradiction') { grid.set(gB); changed = true; }
      else if (sB === 'contradiction') { grid.set(gA); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === 0 && gA[i] !== 0 && gA[i] === gB[i]) { grid[i] = gA[i]; changed = true; }
        }
        if (changed) {
          const w = { n: 0 }; const s = propagate(p, grid, w); work.n += w.n;
          if (s !== 'stuck') return s;
        }
      }
      if (changed) moved = true;
    }
    if (!moved) break;
    const w = { n: 0 }; const s = propagate(p, grid, w); work.n += w.n;
    if (s !== 'stuck') return s;
  }
  return 'stuck';
}

function pickBranch(p, grid) {
  const { width: W, height: H } = p;
  let best = -1, bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y*W+x] === 0) { n++; if (first < 0) first = y*W+x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y*W+x] === 0) { n++; if (first < 0) first = y*W+x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  if (best < 0) return null;
  return { cell: best, first: 1 };
}

function dfs(p, grid, nodes, cfg, depth) {
  const work = { n: 0 };
  let st;
  if (cfg.probeCells > 0 && depth <= cfg.probeDepth) {
    st = probe(p, grid, cfg.probeCells, work);
  } else {
    st = propagate(p, grid, work);
  }
  if (st === 'solved') return verify(p, grid) ? grid : null;
  if (st === 'contradiction') return null;
  nodes.n++;
  if (nodes.n > cfg.nodeBudget) return null;
  const b = pickBranch(p, grid);
  if (!b) return null;
  const order = b.first === 1 ? [1, 2] : [2, 1];
  for (const v of order) {
    const g = grid.slice();
    g[b.cell] = v;
    const r = dfs(p, g, nodes, cfg, depth + 1);
    if (r) return r;
    if (nodes.n > cfg.nodeBudget) return null;
  }
  return null;
}

function solvePuzzle(p, cfg) {
  const grid = new Int8Array(p.width * p.height);
  const work = { n: 0 };
  let st = propagate(p, grid, work);
  if (st === 'solved') return { grid: verify(p, grid) ? grid : null, nodes: 0, work: work.n };
  if (st === 'contradiction') return { grid: null, nodes: 0, work: work.n };
  const nodes = { n: 0 };
  const r = dfs(p, grid, nodes, cfg, 0);
  return { grid: r, nodes: nodes.n, work: work.n };
}

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === 1 ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(I).sort()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cells = p.width * p.height;
  const cfg = cells <= 2500
    ? { nodeBudget: 20000, probeCells: 100000, probeDepth: 0 }
    : { nodeBudget: 100, probeCells: 0, probeDepth: 0 };
  const { grid } = solvePuzzle(p, cfg);
  const g = grid ?? new Int8Array(cells);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, g));
}
