// A faster drop-in for makefun-diff 1.0.0: the same patch, the same edit script,
// computed with a typed-array Myers search instead of jsdiff's object paths.
//
// The rule, as makefun-diff 1.0.0's header states it: lines are cut after every
// "\n" (a last line without one is a line too); the common prefix is kept, then
// the common suffix of what is left; between them Myers's greedy search keeps,
// on each diagonal, the path reaching furthest into the old text, taking the
// deletion when a deletion and an insertion reach the same point, never moving
// past either text's end, pruning no edge diagonal, and following every run of
// equal lines as far as it goes; the first path to reach both ends is the script.
// The patch is then built exactly as makefun-diff builds it (3 kept lines of
// context, runs at most 6 kept lines apart sharing a hunk, deletions before
// insertions, "%" after a line with no newline).
//
// Speed comes from three changes, none of which changes the script:
//   - lines are interned to integer ids once, so every comparison is an int ===;
//   - the search keeps, per edit distance d, one Int32Array of furthest x per
//     diagonal (the V trace), instead of a linked path object per diagonal;
//   - the script is rebuilt by walking that trace backwards, applying the same
//     deletion-on-tie choice the forward search made at each step.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  const len = text.length;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      lines.push(text.slice(start));
      break;
    }
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
  return lines;
}

/**
 * The runs of the edit script of a into b: [{ kind, count }], in order.
 * a and b are Int32Arrays of interned line ids, already prefix/suffix trimmed.
 *
 * The trace stores, per edit distance d, one Int32Array of length 2d+1:
 * V[d][(k+d)/2] is the count of old lines consumed on diagonal k after the
 * snake, plus one (0 means no path reached that diagonal, so a fresh array
 * needs no fill). Row d-1's entry for diagonal k-1 sits at index (k+d)/2 - 1,
 * and for k+1 at index (k+d)/2, so as k steps by 2 the insertion candidate of
 * one step becomes the deletion candidate of the next.
 */
function editRuns(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0 && m === 0) return [];
  if (n === 0) return [{ kind: INSERT, count: m }];
  if (m === 0) return [{ kind: DELETE, count: n }];

  const V = [];
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) { x++; y++; }
  V.push(new Int32Array([x + 1]));
  if (x === n && y === m) return [];
  const maxD = n + m;
  const kEnd = n - m;
  let D = -1;
  for (let d = 1; d <= maxD; d++) {
    const row = new Int32Array(2 * d + 1);
    const prev = V[d - 1];
    let prevDel = 0;
    let cur = prev[0];
    let done = false;
    for (let k = -d, j = 0; k <= d; k += 2, j++) {
      // Deletion candidate: from diagonal k-1, one more old line.
      let delX = -1;
      if (prevDel !== 0) {
        const xp = prevDel - 1;
        if (xp < n) delX = xp + 1;
      }
      // Insertion candidate: from diagonal k+1, old count unchanged.
      let insX = -1;
      if (cur !== 0) {
        const xp = cur - 1;
        if (xp - k - 2 < m) insX = xp;
      }
      prevDel = cur;
      cur = j + 1 < prev.length ? prev[j + 1] : 0;
      if (delX < 0 && insX < 0) continue;
      // The deletion wins on a tie (delX >= insX), exactly as the reference.
      x = delX >= insX ? delX : insX;
      y = x - k;
      while (x < n && y < m && a[x] === b[y]) { x++; y++; }
      row[j] = x + 1;
      if (k === kEnd && x === n) { D = d; done = true; break; }
    }
    V.push(row);
    if (done) break;
  }
  if (D === -1) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack: from (n, m) at depth D, redo each step's choice from V[d-1].
  const ops = []; // reversed: { kind, count } with count 1, plus KEEP runs
  x = n;
  y = m;
  let k = kEnd;
  for (let d = D; d >= 1; d--) {
    const j = (k + d) >> 1;
    const prev = V[d - 1];
    let delX = -1;
    const pxDel = j - 1 >= 0 ? prev[j - 1] : 0;
    if (pxDel !== 0) {
      const xp = pxDel - 1;
      if (xp < n) delX = xp + 1;
    }
    let insX = -1;
    const pxIns = prev[j];
    if (pxIns !== 0) {
      const xp = pxIns - 1;
      if (xp - k - 2 < m) insX = xp;
    }
    if (delX >= 0 && (insX < 0 || delX >= insX)) {
      // Deletion: the line a[delX-1] went, after a snake of x-delX kept lines.
      if (x > delX) ops.push({ kind: KEEP, count: x - delX });
      ops.push({ kind: DELETE, count: 1 });
      x = delX - 1;
      y = x - (k - 1);
      k = k - 1;
    } else {
      // Insertion: the line b[insX-k-1] came in, after a snake of x-insX kept lines.
      if (x > insX) ops.push({ kind: KEEP, count: x - insX });
      ops.push({ kind: INSERT, count: 1 });
      x = insX;
      y = x - (k + 1);
      k = k + 1;
    }
  }
  // The initial snake, from (0, 0) to where the backtrack stopped.
  if (x > 0) ops.push({ kind: KEEP, count: x });
  ops.reverse();
  // Coalesce consecutive runs of one kind.
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op.kind) last.count += op.count;
    else runs.push({ kind: op.kind, count: op.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** make.fun's own patch of input.old into input.new, as makefun-diff 1.0.0 returns it. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;
  // Intern lines to ids (one Map per text pair; nothing is kept across cases).
  const ids = new Map();
  const a = new Int32Array(n);
  const b = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    const s = aLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = ids.size; ids.set(s, id); }
    a[i] = id;
  }
  for (let i = 0; i < m; i++) {
    const s = bLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = ids.size; ids.set(s, id); }
    b[i] = id;
  }
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, aLines[at]));
  }
  return out.join('');
}
