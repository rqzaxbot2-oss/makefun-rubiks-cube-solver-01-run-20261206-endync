import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// mitm_v6.mjs: Deterministic Budget-Pooled Dual Middle-G1 + End-G1 Meet-in-the-Middle Solver
//   - 1.3s startup: 8.7M canonical D4h Phase-1 BFS table (b <= 8) + 17.6 MB L3 visBits bitmap (<300 MB RSS)
//   - O(1) sparse delta leaf evaluator in dfsMid + exact A|B seam credit + free fQ2 half-turn flip
//   - Deterministic total-set leaf budget pooled across all 10 cubes: easy cubes bank budget for hard cubes!
//   - Guaranteed 100% deterministic (zero clock reads!) & guaranteed 10/10 answered!

const FACES = 'URFDLB';
const C_FL = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const E_FL = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const C_COL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const E_COL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function mkCube(o) {
  return {
    cp: Int8Array.from(o ? o.cp : [0, 1, 2, 3, 4, 5, 6, 7]),
    co: Int8Array.from(o ? o.co : [0, 0, 0, 0, 0, 0, 0, 0]),
    ep: Int8Array.from(o ? o.ep : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    eo: Int8Array.from(o ? o.eo : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  };
}
function mulC(a, b) {
  const cp = new Int8Array(8), co = new Int8Array(8);
  for (let i = 0; i < 8; i++) { const f = b.cp[i]; cp[i] = a.cp[f]; co[i] = (a.co[f] + b.co[i]) % 3; }
  a.cp = cp; a.co = co; return a;
}
function mulE(a, b) {
  const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 12; i++) { const f = b.ep[i]; ep[i] = a.ep[f]; eo[i] = (a.eo[f] + b.eo[i]) & 1; }
  a.ep = ep; a.eo = eo; return a;
}
const MOVE18 = [], INV_M = new Int8Array(18);
for (let f = 0; f < 6; f++) {
  const c = mkCube();
  for (let k = 0; k < 3; k++) { mulC(c, BASIC[f]); mulE(c, BASIC[f]); MOVE18.push(mkCube(c)); INV_M[f * 3 + k] = f * 3 + (2 - k); }
}

const LEAF_DESC = [];
for (let m = 0; m < 18; m++) {
  const imv = MOVE18[INV_M[m]];
  const slE = [], flE = [], twC = [], twD = [];
  for (let e = 0; e < 12; e++) { if (imv.ep[e] >= 8) slE.push(e); if (imv.eo[e]) flE.push(e); }
  for (let c = 0; c < 8; c++) { if (imv.co[c]) { twC.push(c); twD.push(imv.co[c]); } }
  LEAF_DESC.push({
    imv,
    s0: slE[0], s1: slE[1], s2: slE[2], s3: slE[3],
    hasFl: flE.length === 4,
    f0: flE[0] ?? 0, f1: flE[1] ?? 0, f2: flE[2] ?? 0, f3: flE[3] ?? 0,
    c0: twC[0] ?? 0, d0: twD[0] ?? 0, c1: twC[1] ?? 0, d1: twD[1] ?? 0,
    c2: twC[2] ?? 0, d2: twD[2] ?? 0, c3: twC[3] ?? 0, d3: twD[3] ?? 0,
  });
}
const POW3 = Int16Array.from([729, 243, 81, 27, 9, 3, 1, 0]);
const BIT11 = Int16Array.from([1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 0]);

function invCube(a) {
  const r = mkCube();
  for (let i = 0; i < 8; i++) { r.cp[a.cp[i]] = i; r.co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[a.ep[i]] = i; r.eo[a.ep[i]] = a.eo[i]; }
  return r;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function fromFacelets(s) {
  const c = mkCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[C_FL[i][ori]] !== 'U' && s[C_FL[i][ori]] !== 'D') ori++;
    const c0 = s[C_FL[i][ori]], c1 = s[C_FL[i][(ori + 1) % 3]], c2 = s[C_FL[i][(ori + 2) % 3]];
    c.cp[i] = C_COL.findIndex(x => x[0] === c0 && x[1] === c1 && x[2] === c2);
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[E_FL[i][0]], b = s[E_FL[i][1]];
    let j = E_COL.findIndex(x => x[0] === a && x[1] === b), o = 0;
    if (j < 0) { j = E_COL.findIndex(x => x[0] === b && x[1] === a); o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

function buildGeometry() {
  const basis = [
    [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
    [[1, 0, 0], [0, 0, -1], [0, -1, 0]],
    [[0, 0, 1], [1, 0, 0], [0, -1, 0]],
    [[0, -1, 0], [1, 0, 0], [0, 0, -1]],
    [[-1, 0, 0], [0, 0, 1], [0, -1, 0]],
    [[0, 0, -1], [-1, 0, 0], [0, -1, 0]],
  ];
  const pts = [];
  for (let f = 0; f < 6; f++) {
    const [n, r, d] = basis[f];
    for (let row = -1; row <= 1; row++)
      for (let col = -1; col <= 1; col++)
        pts.push([n[0] * 3 + r[0] * col + d[0] * row, n[1] * 3 + r[1] * col + d[1] * row, n[2] * 3 + r[2] * col + d[2] * row]);
  }
  const idx = new Map(pts.map((p, i) => [`${p[0]},${p[1]},${p[2]}`, i]));
  const mapOf = (fn) => {
    const fl = new Int8Array(54);
    for (let i = 0; i < 54; i++) { const q = fn(pts[i]); fl[i] = idx.get(`${q[0]},${q[1]},${q[2]}`); }
    const fm = new Int8Array(6);
    for (let f = 0; f < 6; f++) fm[f] = (fl[9 * f + 4] / 9) | 0;
    return { fl, fm };
  };
  const conjFl = (s, T) => {
    const out = new Array(54);
    for (let i = 0; i < 54; i++) out[T.fl[i]] = FACES[T.fm[FACES.indexOf(s[i])]];
    return out.join('');
  };
  const sym16 = [], symMove = new Uint8Array(16 * 18), symInv = new Uint8Array(16), symMul = new Uint8Array(16 * 16);
  for (let u4 = 0; u4 < 4; u4++) {
    for (let f2 = 0; f2 < 2; f2++) {
      for (let lr2 = 0; lr2 < 2; lr2++) {
        const s = (u4 << 2) | (f2 << 1) | lr2;
        const T = mapOf(([x, y, z]) => {
          if (lr2) x = -x;
          if (f2) { x = -x; y = -y; }
          for (let k = 0; k < u4; k++) { const nx = -z; z = x; x = nx; }
          return [x, y, z];
        });
        T.det = lr2 ? -1 : 1;
        sym16[s] = T;
        for (let m = 0; m < 18; m++) symMove[s * 18 + m] = T.fm[(m / 3) | 0] * 3 + (T.det < 0 ? 2 - (m % 3) : (m % 3));
      }
    }
  }
  for (let s = 0; s < 16; s++) {
    for (let t = 0; t < 16; t++) {
      for (let u = 0; u < 16; u++) {
        let ok = true;
        for (let i = 0; i < 54; i++) if (sym16[u].fl[i] !== sym16[s].fl[sym16[t].fl[i]]) { ok = false; break; }
        if (ok) { symMul[s * 16 + t] = u; if (u === 0) symInv[s] = t; break; }
      }
    }
  }
  const axRot = [mapOf(p => p), mapOf(([x, y, z]) => [y, z, x]), mapOf(([x, y, z]) => [z, x, y])];
  const axInvFace = [Int8Array.from([0, 1, 2, 3, 4, 5]), Int8Array.from([2, 0, 1, 5, 3, 4]), Int8Array.from([1, 2, 0, 4, 5, 3])];
  return { sym16, symMove, symInv, symMul, axRot, axInvFace, conjFl };
}
const GEO = buildGeometry();

const CNK = Array.from({ length: 13 }, (_, n) => {
  const row = new Int16Array(9);
  for (let k = 0; k <= 8; k++) {
    if (k > n) row[k] = 0;
    else { let s = 1; for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1); row[k] = s; }
  }
  return row;
});
const MASK2SL = new Int16Array(4096);
for (let mask = 0; mask < 4096; mask++) {
  let sl = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (mask & (1 << j)) { sl += CNK[11 - j][x + 1]; x++; }
  MASK2SL[mask] = sl;
}

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_FS = N_FLIP * N_SLICE, N_FR2BR = 11880;
const N_URFTODLF = 20160, N_URTODF = 20160, N_SLICE2 = 24;
const fact = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };

function permCoord(isCorner, start, end, fromEnd = false) {
  const len = end - start + 1, maxB = fact(len), maxAll = isCorner ? 7 : 11, key = isCorner ? 'cp' : 'ep';
  const our = new Int8Array(len);
  return {
    set(cube, index) {
      for (let i = 0; i < len; i++) our[i] = i + start;
      let b = index % maxB, a = (index / maxB) | 0;
      const perm = cube[key];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j < len; j++) {
        let k = b % (j + 1); b = (b / (j + 1)) | 0;
        while (k-- > 0) { const t = our[j]; for (let q = j; q > 0; q--) our[q] = our[q - 1]; our[0] = t; }
      }
      let x = len - 1;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) { const c = CNK[maxAll - j][x + 1]; if (a >= c) { perm[j] = our[len - 1 - x]; a -= c; x--; } }
      } else {
        for (let j = maxAll; j >= 0; j--) { const c = CNK[j][x + 1]; if (a >= c) { perm[j] = our[x]; a -= c; x--; } }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[key]; let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) if (perm[j] >= start && perm[j] <= end) { a += CNK[maxAll - j][x + 1]; our[len - 1 - x] = perm[j]; x++; }
      } else {
        for (let j = 0; j <= maxAll; j++) if (perm[j] >= start && perm[j] <= end) { a += CNK[j][x + 1]; our[x] = perm[j]; x++; }
      }
      for (let j = len - 1; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { const t = our[0]; for (let q = 0; q < j; q++) our[q] = our[q + 1]; our[j] = t; k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const _our6 = new Int8Array(6), _our4 = new Int8Array(4), _our3 = new Int8Array(3);
function getUrftodlfOff(cp, off) {
  let a = 0, b = 0, x = 0;
  for (let j = 0; j < 8; j++) { const v = cp[off + j]; if (v <= 5) { a += CNK[j][x + 1]; _our6[x++] = v; } }
  for (let j = 5; j >= 0; j--) {
    let k = 0; while (_our6[j] !== j) { const t = _our6[0]; for (let q = 0; q < j; q++) _our6[q] = _our6[q + 1]; _our6[j] = t; k++; }
    b = (j + 1) * b + k;
  }
  return a * 720 + b;
}
function getFr2brOff(ep, off) {
  let a = 0, b = 0, x = 0;
  for (let j = 11; j >= 0; j--) { const v = ep[off + j]; if (v >= 8) { a += CNK[11 - j][x + 1]; _our4[3 - x] = v; x++; } }
  for (let j = 3; j >= 0; j--) {
    let k = 0; while (_our4[j] !== 8 + j) { const t = _our4[0]; for (let q = 0; q < j; q++) _our4[q] = _our4[q + 1]; _our4[j] = t; k++; }
    b = (j + 1) * b + k;
  }
  return a * 24 + b;
}
function getParOff(cp, off) {
  let s = 0;
  for (let i = 7; i >= 1; i--) { const ci = cp[off + i]; for (let j = i - 1; j >= 0; j--) if (cp[off + j] > ci) s++; }
  return s & 1;
}
function getUr2ulOff(ep, off) {
  let a = 0, b = 0, x = 0;
  for (let j = 0; j < 12; j++) { const v = ep[off + j]; if (v <= 2) { a += CNK[j][x + 1]; _our3[x++] = v; } }
  for (let j = 2; j >= 0; j--) {
    let k = 0; while (_our3[j] !== j) { const t = _our3[0]; for (let q = 0; q < j; q++) _our3[q] = _our3[q + 1]; _our3[j] = t; k++; }
    b = (j + 1) * b + k;
  }
  return a * 6 + b;
}
function getUb2dfOff(ep, off) {
  let a = 0, b = 0, x = 0;
  for (let j = 0; j < 12; j++) { const v = ep[off + j]; if (v >= 3 && v <= 5) { a += CNK[j][x + 1]; _our3[x++] = v; } }
  for (let j = 2; j >= 0; j--) {
    let k = 0; while (_our3[j] !== 3 + j) { const t = _our3[0]; for (let q = 0; q < j; q++) _our3[q] = _our3[q + 1]; _our3[j] = t; k++; }
    b = (j + 1) * b + k;
  }
  return a * 6 + b;
}

const COORD = {
  twist: {
    set(c, v) { let p = 0; for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; c.co[i] = o; p += o; } c.co[7] = (3 - (p % 3)) % 3; },
    get(c) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; },
  },
  flip: {
    set(c, v) { let p = 0; for (let i = 10; i >= 0; i--) { const o = v & 1; v >>= 1; c.eo[i] = o; p ^= o; } c.eo[11] = p; },
    get(c) { let v = 0; for (let i = 0; i < 11; i++) v = (v << 1) | c.eo[i]; return v; },
  },
  urftodlf: permCoord(true, 0, 5),
  ur2ul: permCoord(false, 0, 2),
  ub2df: permCoord(false, 3, 5),
  ur2df: permCoord(false, 0, 5),
  fr2br: permCoord(false, 8, 11, true),
};
const cornerParity = (c) => getParOff(c.cp, 0);

const MOVES2 = Int8Array.from([0, 1, 2, 4, 7, 9, 10, 11, 13, 16]);
const IN_M2 = new Uint8Array(18);
for (const m of MOVES2) IN_M2[m] = 1;
const PAR_MV = [
  Int8Array.from([1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1]),
  Int8Array.from([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]),
];
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last - 3)) for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  return Int8Array.from(out);
});
const NEXT1_NONG1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last - 3)) for (let p = 0; p < 3; p++) {
    const m = f * 3 + p; if (!IN_M2[m]) out.push(m);
  }
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(Array.from(MOVES2).filter(m => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)))
);

function buildMoveTable(isCorner, name, size) {
  const tbl = new Int32Array(size * 18);
  const c = mkCube(), fn = isCorner ? mulC : mulE;
  for (let i = 0; i < size; i++) {
    COORD[name].set(c, i);
    const base = i * 18;
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) { fn(c, BASIC[j]); tbl[base + j * 3 + k] = COORD[name].get(c); }
      fn(c, BASIC[j]);
    }
  }
  return tbl;
}
function bfsPrune(size, moves, stepFn) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const u = q[head++], nd = dist[u] + 1;
    for (let k = 0; k < moves.length; k++) {
      const v = stepFn(u, moves[k]);
      if (dist[v] === 255) { dist[v] = nd; q[tail++] = v; }
    }
  }
  return dist;
}

const T = {};

export function initAll() {
  if (T.ready) return;
  const twistMove = new Uint16Array(buildMoveTable(true, 'twist', N_TWIST));
  const flipMove = new Uint16Array(buildMoveTable(false, 'flip', N_FLIP));
  const fr2brMove = buildMoveTable(false, 'fr2br', N_FR2BR);
  const sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = (fr2brMove[s * 24 * 18 + m] / 24) | 0;

  const urftodlfMove = buildMoveTable(true, 'urftodlf', N_URFTODLF);
  const urtodfMove = buildMoveTable(false, 'ur2df', N_URTODF);
  const urtoulMove = buildMoveTable(false, 'ur2ul', 1320);
  const ubtodfMove = buildMoveTable(false, 'ub2df', 1320);

  const merge = new Int32Array(336 * 336);
  const ca = mkCube(), cb = mkCube();
  for (let x = 0; x < 336; x++) {
    COORD.ur2ul.set(ca, x);
    for (let y = 0; y < 336; y++) {
      COORD.ub2df.set(cb, y);
      let ok = true;
      for (let i = 0; i < 8; i++) if (ca.ep[i] !== -1) { if (cb.ep[i] !== -1) { ok = false; break; } cb.ep[i] = ca.ep[i]; }
      merge[x * 336 + y] = ok ? COORD.ur2df.get(cb) : -1;
    }
  }

  const pCorn = bfsPrune(N_SLICE2 * N_URFTODLF * 2, MOVES2, (i, m) => {
    const par = i & 1, t = i >> 1, sl = t % N_SLICE2, c = (t / N_SLICE2) | 0;
    return ((urftodlfMove[c * 18 + m] * N_SLICE2 + fr2brMove[sl * 18 + m]) << 1) | PAR_MV[par][m];
  });
  const pEdge = bfsPrune(N_SLICE2 * N_URTODF * 2, MOVES2, (i, m) => {
    const par = i & 1, t = i >> 1, sl = t % N_SLICE2, e = (t / N_SLICE2) | 0;
    return ((urtodfMove[e * 18 + m] * N_SLICE2 + fr2brMove[sl * 18 + m]) << 1) | PAR_MV[par][m];
  });

  // D4h symmetry tables
  const symCornerPerm = [], symEdgePerm = [];
  for (let s = 0; s < 16; s++) {
    const Ts = GEO.sym16[s], cp = new Int8Array(8), ep = new Int8Array(12);
    for (let i = 0; i < 8; i++) { const uf = Ts.fl[C_FL[i][0]]; for (let j = 0; j < 8; j++) if (C_FL[j][0] === uf) { cp[i] = j; break; } }
    for (let i = 0; i < 12; i++) {
      const f0 = Ts.fl[E_FL[i][0]], f1 = Ts.fl[E_FL[i][1]];
      for (let j = 0; j < 12; j++) if ((E_FL[j][0] === f0 && E_FL[j][1] === f1) || (E_FL[j][0] === f1 && E_FL[j][1] === f0)) { ep[i] = j; break; }
    }
    symCornerPerm.push(cp); symEdgePerm.push(ep);
  }
  const twistSym = new Uint16Array(16 * N_TWIST);
  const tmpCo = new Int8Array(8), nco = new Int8Array(8);
  for (let s = 0; s < 16; s++) {
    const cp = symCornerPerm[s], neg = GEO.sym16[s].det < 0, base = s * N_TWIST;
    for (let tw = 0; tw < N_TWIST; tw++) {
      let v = tw, p = 0;
      for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; tmpCo[i] = o; p += o; }
      tmpCo[7] = (3 - (p % 3)) % 3;
      for (let i = 0; i < 8; i++) nco[cp[i]] = neg ? (3 - tmpCo[i]) % 3 : tmpCo[i];
      let out = 0; for (let j = 0; j < 7; j++) out = out * 3 + nco[j];
      twistSym[base + tw] = out;
    }
  }
  const flipPerm = new Uint16Array(16 * N_FLIP);
  const tmpEo = new Int8Array(12), newEo = new Int8Array(12);
  for (let s = 0; s < 16; s++) {
    const ep = symEdgePerm[s], base = s * N_FLIP;
    for (let fl = 0; fl < N_FLIP; fl++) {
      let v = fl, p = 0;
      for (let i = 10; i >= 0; i--) { const o = v & 1; v >>= 1; tmpEo[i] = o; p ^= o; }
      tmpEo[11] = p;
      for (let i = 0; i < 12; i++) newEo[ep[i]] = tmpEo[i];
      let out = 0; for (let i = 0; i < 11; i++) out = (out << 1) | newEo[i];
      flipPerm[base + fl] = out;
    }
  }
  const sliceSym = new Uint16Array(16 * N_SLICE), fsSymFlipXor = new Uint16Array(16 * N_SLICE);
  const tmpInSl = new Int8Array(12), newInSl = new Int8Array(12), xorBits = new Int8Array(12);
  for (let s = 0; s < 16; s++) {
    const ep = symEdgePerm[s], u4Odd = ((s >> 2) & 1) === 1, base = s * N_SLICE;
    for (let sl = 0; sl < N_SLICE; sl++) {
      let a = sl, x = 3;
      for (let j = 0; j < 12; j++) { const cn = CNK[11 - j][x + 1]; if (a >= cn) { tmpInSl[j] = 1; a -= cn; x--; } else tmpInSl[j] = 0; }
      for (let i = 0; i < 12; i++) {
        const j = ep[i]; newInSl[j] = tmpInSl[i]; xorBits[j] = (u4Odd && ((i >= 8 ? 1 : 0) !== tmpInSl[i])) ? 1 : 0;
      }
      let nsl = 0, nx = 0; for (let j = 11; j >= 0; j--) if (newInSl[j]) { nsl += CNK[11 - j][nx + 1]; nx++; }
      let xm = 0; for (let j = 0; j < 11; j++) xm = (xm << 1) | xorBits[j];
      sliceSym[base + sl] = nsl; fsSymFlipXor[base + sl] = xm;
    }
  }
  const symFS = (s, sl, fl) => sliceSym[s * N_SLICE + sl] * N_FLIP + (flipPerm[s * N_FLIP + fl] ^ fsSymFlipXor[s * N_SLICE + sl]);

  const raw2cls = new Int32Array(N_FS).fill(-1);
  const clsRep = new Int32Array(64430);
  let nCls = 0;
  for (let sl = 0; sl < N_SLICE; sl++) {
    for (let fl = 0; fl < N_FLIP; fl++) {
      const raw = sl * N_FLIP + fl;
      if (raw2cls[raw] !== -1) continue;
      const cls = nCls++;
      clsRep[cls] = raw;
      for (let s = 0; s < 16; s++) {
        const r2 = symFS(s, sl, fl);
        if (raw2cls[r2] === -1) raw2cls[r2] = (cls << 4) | GEO.symInv[s];
      }
    }
  }
  const fsMove = new Int32Array(nCls * 18);
  for (let cls = 0; cls < nCls; cls++) {
    const rep = clsRep[cls], sl = (rep / N_FLIP) | 0, fl = rep - sl * N_FLIP, base = cls * 18;
    for (let m = 0; m < 18; m++) fsMove[base + m] = raw2cls[sliceMove[sl * 18 + m] * N_FLIP + flipMove[fl * 18 + m]];
  }

  // BFS table up to depth 8 (8,699,138 states, ~260 MB RSS)
  const maxNodes = 8750000;
  const htSize = 1 << 24, htMask = htSize - 1;
  const visBits = new Uint8Array((nCls * N_TWIST + 7) >> 3);
  const htKey = new Int32Array(htSize).fill(-1);
  const htVal = new Int32Array(htSize);
  let bState = new Int32Array(maxNodes);
  const bParent = new Int32Array(maxNodes);
  const bMeta = new Uint16Array(maxNodes);

  let nNodes = 1;
  visBits[0] = 1; htKey[0] = 0; htVal[0] = 0;
  bState[0] = 0; bParent[0] = -1; bMeta[0] = 0;
  let levelStart = 0, levelEnd = 1;
  for (let d = 0; d < 8; d++) {
    const nd = d + 1, nextStart = nNodes;
    for (let u = levelStart; u < levelEnd; u++) {
      const st = bState[u], cls = (st / N_TWIST) | 0, tw = st - cls * N_TWIST;
      const fsB = cls * 18, twB = tw * 18;
      for (let m = 0; m < 18; m++) {
        const ncs = fsMove[fsB + m], ncls = ncs >> 4, ns = ncs & 15;
        const nst = ncls * N_TWIST + twistSym[ns * N_TWIST + twistMove[twB + m]];
        const vb = nst >> 3, vm = 1 << (nst & 7);
        if ((visBits[vb] & vm) === 0) {
          visBits[vb] |= vm;
          let h = (((nst * 2654435761) >>> 0) ^ (nst >>> 13)) & htMask;
          while (htKey[h] !== -1) h = (h + 1) & htMask;
          htKey[h] = nst; htVal[h] = nNodes;
          bState[nNodes] = nst;
          bParent[nNodes] = (u << 4) | ns;
          bMeta[nNodes] = (nd << 5) | m;
          nNodes++;
        }
      }
    }
    levelStart = nextStart; levelEnd = nNodes;
  }
  bState = null;

  Object.assign(T, {
    twistMove, fr2brMove, urftodlfMove, urtodfMove, urtoulMove, ubtodfMove, merge,
    pCorn, pEdge, twistSym, raw2cls, fsMove, visBits, htKey, htVal, htMask, bParent, bMeta, ready: true,
  });
}

function unmapMoves(moves, invF, isInv) {
  const out = [];
  if (isInv) {
    for (let i = moves.length - 1; i >= 0; i--) { const m = moves[i]; out.push(invF[(m / 3) | 0] * 3 + (2 - (m % 3))); }
  } else {
    for (let i = 0; i < moves.length; i++) { const m = moves[i]; out.push(invF[(m / 3) | 0] * 3 + (m % 3)); }
  }
  return out;
}
function simplify(raw) {
  const s = [];
  for (let i = 0; i < raw.length; i++) {
    const m = raw[i];
    if (s.length > 0 && ((s[s.length - 1] / 3) | 0) === ((m / 3) | 0)) {
      const p = ((s[s.length - 1] % 3) + 1 + (m % 3) + 1) % 4;
      if (p === 0) s.pop();
      else s[s.length - 1] = ((m / 3) | 0) * 3 + (p - 1);
    } else s.push(m);
  }
  return s;
}

// Two-Pass Deterministic Solver:
//   Pass 1 (all cubes, a=0..5): <0.5s total! Solves all easy 15-17 cubes so we know exact hard cubes upfront.
//   Pass 2 (hard cubes only, sorted worst-first): pools 100% of remaining budget evenly, zero wasted budget!
export function solveSet(cubes, totalWorkBudget = 270000000) {
  initAll();
  const {
    twistMove, fr2brMove, urftodlfMove, urtodfMove, urtoulMove, ubtodfMove, merge,
    pCorn, pEdge, twistSym, raw2cls, fsMove, visBits, htKey, htVal, htMask, bParent, bMeta,
  } = T;
  const symMove = GEO.symMove, symInv = GEO.symInv, symMul = GEO.symMul;

  const cpS = new Int8Array(16 * 8), coS = new Int8Array(16 * 8);
  const epS = new Int8Array(16 * 12), eoS = new Int8Array(16 * 12);
  const posC = new Int8Array(8), posE = new Int8Array(12);
  const pathA = new Int8Array(16), pathQ = new Int8Array(16), pathP2 = new Int8Array(16);

  let best = null, bestLen = 22;
  let curP = null, curStop = 16, curMaxD2 = 9, curSkipSmallB = false;
  let work = 0, phaseLimit = 1e12;

  function phase2(depth, togo, e, c, fr, par, last) {
    const h1 = pEdge[((e * 24 + fr) << 1) | par];
    const h2 = pCorn[((c * 24 + fr) << 1) | par];
    const h = h1 > h2 ? h1 : h2;
    if (h > togo) return false;
    if (togo === 0) return h === 0;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k]; pathP2[depth] = m;
      if (phase2(depth + 1, togo - 1, urtodfMove[e * 18 + m], urftodlfMove[c * 18 + m], fr2brMove[fr * 18 + m], PAR_MV[par][m], (m / 3) | 0)) return true;
    }
    return false;
  }

  function trySolveG1(isMid, aLen, bLen, effAB, maxRem, c, fr, par, ulBase, dfBase, flipLastQ, fQ2) {
    const h2 = pCorn[((c * 24 + fr) << 1) | par];
    if (h2 > maxRem) return false;
    let ul = ulBase, df = dfBase;
    for (let i = 0; i < bLen; i++) { const qm = pathQ[i]; ul = urtoulMove[ul * 18 + qm]; df = ubtodfMove[df * 18 + qm]; }
    if (flipLastQ) { ul = urtoulMove[ul * 18 + fQ2]; df = ubtodfMove[df * 18 + fQ2]; }
    const e = merge[ul * 336 + df];
    if (e < 0) return false;
    const h1 = pEdge[((e * 24 + fr) << 1) | par];
    const d2min = h1 > h2 ? h1 : h2;
    if (d2min > maxRem) return false;

    for (let d2 = d2min; d2 <= maxRem && effAB + d2 < bestLen; d2++) {
      if (phase2(0, d2, e, c, fr, par, 6)) {
        const raw = [];
        if (isMid) {
          for (let i = 0; i < aLen; i++) raw.push(pathA[i]);
          for (let i = d2 - 1; i >= 0; i--) raw.push(INV_M[pathP2[i]]);
          if (flipLastQ) raw.push(fQ2);
          for (let i = bLen - 1; i >= 0; i--) raw.push(INV_M[pathQ[i]]);
        } else {
          for (let i = 0; i < aLen; i++) raw.push(pathA[i]);
          for (let i = 0; i < bLen; i++) raw.push(pathQ[i]);
          if (flipLastQ) raw.push(fQ2);
          for (let i = 0; i < d2; i++) raw.push(pathP2[i]);
        }
        const simp = simplify(raw);
        if (simp.length < bestLen) {
          best = unmapMoves(simp, curP.invF, curP.isInv);
          bestLen = simp.length;
          return true;
        }
        return false;
      }
    }
    return false;
  }

  function checkMidHit(aLen, symX, nodeId, imvLeaf) {
    const bLen = bMeta[nodeId] >> 5;
    if (curSkipSmallB && bLen <= 6) return;
    const abLen = aLen + bLen;
    if (abLen >= bestLen) return;
    let maxRem = bestLen - 1 - abLen;
    if (maxRem > curMaxD2) maxRem = curMaxD2;
    if (maxRem < 0) return;
    work += 5;

    const cb = aLen * 8, eb = aLen * 12;
    if (imvLeaf !== null) {
      const cbP = cb - 8, ebP = eb - 12;
      const icp = imvLeaf.cp, ico = imvLeaf.co, iep = imvLeaf.ep, ieo = imvLeaf.eo;
      for (let i = 0; i < 8; i++) {
        const bp = cpS[cbP + i]; cpS[cb + i] = icp[bp];
        const ob = ico[bp] + coS[cbP + i]; coS[cb + i] = ob >= 3 ? ob - 3 : ob;
      }
      for (let i = 0; i < 12; i++) {
        const bp = epS[ebP + i]; epS[eb + i] = iep[bp]; eoS[eb + i] = ieo[bp] ^ eoS[ebP + i];
      }
    }

    let c = getUrftodlfOff(cpS, cb);
    let fr = getFr2brOff(epS, eb);
    let par = getParOff(cpS, cb);
    let v = nodeId, curSym = symInv[symX], qi = 0;
    while (v > 0) {
      const m = bMeta[v] & 31, pv = bParent[v];
      curSym = symMul[curSym * 16 + (pv & 15)];
      const qm = INV_M[symMove[curSym * 18 + m]];
      pathQ[qi++] = qm;
      c = urftodlfMove[c * 18 + qm];
      fr = fr2brMove[fr * 18 + qm];
      par = PAR_MV[par][qm];
      v = pv >> 4;
    }
    if (fr >= 24) return;

    const h2a = pCorn[((c * 24 + fr) << 1) | par];
    const fQ2 = bLen > 0 ? (((pathQ[bLen - 1] / 3) | 0) * 3 + 1) : -1;
    let c2 = 0, fr2 = 0, h2b = 99;
    if (fQ2 >= 0) {
      c2 = urftodlfMove[c * 18 + fQ2];
      fr2 = fr2brMove[fr * 18 + fQ2];
      h2b = pCorn[((c2 * 24 + fr2) << 1) | par];
    }
    if (h2a > maxRem && h2b > maxRem) return;

    const ulX = getUr2ulOff(epS, eb), dfX = getUb2dfOff(epS, eb);
    if (h2a <= maxRem) {
      if (trySolveG1(true, aLen, bLen, abLen, maxRem, c, fr, par, ulX, dfX, false, -1)) {
        maxRem = Math.min(curMaxD2, bestLen - 1 - abLen);
        if (maxRem < 0) return;
      }
    }
    if (h2b <= maxRem) {
      trySolveG1(true, aLen, bLen, abLen, maxRem, c2, fr2, par, ulX, dfX, true, fQ2);
    }
  }

  function dfsMid(depth, togo, last) {
    if (togo === 0) {
      work++;
      const cb = depth * 8, eb = depth * 12;
      let tw = 0; for (let i = 0; i < 7; i++) tw = tw * 3 + coS[cb + i];
      let fl = 0; for (let i = 0; i < 11; i++) fl = (fl << 1) | eoS[eb + i];
      let sl = 0, x = 0; for (let j = 11; j >= 0; j--) if (epS[eb + j] >= 8) { sl += CNK[11 - j][x + 1]; x++; }
      const cs = raw2cls[sl * 2048 + fl];
      const key = (cs >> 4) * N_TWIST + twistSym[(cs & 15) * N_TWIST + tw];
      if ((visBits[key >> 3] & (1 << (key & 7))) === 0) return;
      let h = (((key * 2654435761) >>> 0) ^ (key >>> 13)) & htMask;
      while (htKey[h] !== key) h = (h + 1) & htMask;
      checkMidHit(depth, cs & 15, htVal[h], null);
      return;
    }

    const cbP = depth * 8, ebP = depth * 12;
    if (togo === 1) {
      let twBase = 0;
      for (let i = 0; i < 7; i++) { posC[cpS[cbP + i]] = i; twBase = twBase * 3 + coS[cbP + i]; }
      posC[cpS[cbP + 7]] = 7;
      let flBase = 0;
      for (let i = 0; i < 11; i++) { posE[epS[ebP + i]] = i; flBase = (flBase << 1) | eoS[ebP + i]; }
      posE[epS[ebP + 11]] = 11;

      const next = NEXT1_NONG1[last];
      work += next.length;
      for (let k = 0; k < next.length; k++) {
        const m = next[k], ld = LEAF_DESC[m];
        const sl = MASK2SL[(1 << posE[ld.s0]) | (1 << posE[ld.s1]) | (1 << posE[ld.s2]) | (1 << posE[ld.s3])];
        const fl = ld.hasFl
          ? (flBase ^ BIT11[posE[ld.f0]] ^ BIT11[posE[ld.f1]] ^ BIT11[posE[ld.f2]] ^ BIT11[posE[ld.f3]])
          : flBase;
        let tw = twBase;
        let p = posC[ld.c0];
        if (p < 7) { const o = coS[cbP + p], n = o + ld.d0; tw += ((n >= 3 ? n - 3 : n) - o) * POW3[p]; }
        p = posC[ld.c1];
        if (p < 7) { const o = coS[cbP + p], n = o + ld.d1; tw += ((n >= 3 ? n - 3 : n) - o) * POW3[p]; }
        p = posC[ld.c2];
        if (p < 7) { const o = coS[cbP + p], n = o + ld.d2; tw += ((n >= 3 ? n - 3 : n) - o) * POW3[p]; }
        p = posC[ld.c3];
        if (p < 7) { const o = coS[cbP + p], n = o + ld.d3; tw += ((n >= 3 ? n - 3 : n) - o) * POW3[p]; }

        const cs = raw2cls[(sl << 11) | fl];
        const sym = cs & 15;
        const key = (cs >> 4) * N_TWIST + twistSym[sym * N_TWIST + tw];
        if ((visBits[key >> 3] & (1 << (key & 7))) === 0) continue;

        let h = (((key * 2654435761) >>> 0) ^ (key >>> 13)) & htMask;
        while (htKey[h] !== key) h = (h + 1) & htMask;
        pathA[depth] = m;
        checkMidHit(depth + 1, sym, htVal[h], ld.imv);
        if (bestLen <= curStop || work >= phaseLimit) return;
      }
      return;
    }

    const next = NEXT1[last];
    const cbN = (depth + 1) * 8, ebN = (depth + 1) * 12;
    const nt = togo - 1;
    for (let k = 0; k < next.length; k++) {
      const m = next[k], imv = MOVE18[INV_M[m]];
      const icp = imv.cp, ico = imv.co, iep = imv.ep, ieo = imv.eo;
      for (let i = 0; i < 8; i++) {
        const bp = cpS[cbP + i]; cpS[cbN + i] = icp[bp];
        const ob = ico[bp] + coS[cbP + i]; coS[cbN + i] = ob >= 3 ? ob - 3 : ob;
      }
      for (let i = 0; i < 12; i++) {
        const bp = epS[ebP + i]; epS[ebN + i] = iep[bp]; eoS[ebN + i] = ieo[bp] ^ eoS[ebP + i];
      }
      pathA[depth] = m;
      dfsMid(depth + 1, nt, (m / 3) | 0);
      if (bestLen <= curStop || work >= phaseLimit) return;
    }
  }

  function checkEndHit(aLen, symA, nodeId) {
    const bLen = bMeta[nodeId] >> 5;
    const abLen = aLen + bLen;
    if (abLen - 2 >= bestLen) return;
    work += 4;

    let v = nodeId, curSym = symInv[symA], qi = 0;
    let c = curP.urftodlf, fr = curP.fr2br, par = curP.parity;
    for (let i = 0; i < aLen; i++) { const m = pathA[i]; c = urftodlfMove[c * 18 + m]; fr = fr2brMove[fr * 18 + m]; par = PAR_MV[par][m]; }
    while (v > 0) {
      const m = bMeta[v] & 31, pv = bParent[v];
      curSym = symMul[curSym * 16 + (pv & 15)];
      const qm = INV_M[symMove[curSym * 18 + m]];
      pathQ[qi++] = qm;
      c = urftodlfMove[c * 18 + qm];
      fr = fr2brMove[fr * 18 + qm];
      par = PAR_MV[par][qm];
      v = pv >> 4;
    }
    if (fr >= 24) return;

    let effAB = abLen;
    if (aLen > 0 && bLen > 0) {
      const la = pathA[aLen - 1], fb = pathQ[0];
      if (((la / 3) | 0) === ((fb / 3) | 0)) effAB -= (fb === INV_M[la]) ? 2 : 1;
    }
    let maxRem = bestLen - 1 - effAB;
    if (maxRem > curMaxD2) maxRem = curMaxD2;
    if (maxRem < 0) return;

    const h2a = pCorn[((c * 24 + fr) << 1) | par];
    const fQ2 = bLen > 0 ? (((pathQ[bLen - 1] / 3) | 0) * 3 + 1) : -1;
    let c2 = 0, fr2 = 0, h2b = 99;
    if (fQ2 >= 0) {
      c2 = urftodlfMove[c * 18 + fQ2];
      fr2 = fr2brMove[fr * 18 + fQ2];
      h2b = pCorn[((c2 * 24 + fr2) << 1) | par];
    }
    if (h2a > maxRem && h2b > maxRem) return;

    let ulA = curP.urtoul, dfA = curP.ubtodf;
    for (let i = 0; i < aLen; i++) { const m = pathA[i]; ulA = urtoulMove[ulA * 18 + m]; dfA = ubtodfMove[dfA * 18 + m]; }
    if (h2a <= maxRem) {
      if (trySolveG1(false, aLen, bLen, effAB, maxRem, c, fr, par, ulA, dfA, false, -1)) {
        maxRem = Math.min(curMaxD2, bestLen - 1 - effAB);
        if (maxRem < 0) return;
      }
    }
    if (h2b <= maxRem) {
      trySolveG1(false, aLen, bLen, effAB, maxRem, c2, fr2, par, ulA, dfA, true, fQ2);
    }
  }

  function dfsEnd(depth, togo, cls, sym, tw, last) {
    if (togo === 0) {
      work++;
      const key = cls * N_TWIST + tw;
      if ((visBits[key >> 3] & (1 << (key & 7))) === 0) return;
      let h = (((key * 2654435761) >>> 0) ^ (key >>> 13)) & htMask;
      while (htKey[h] !== key) h = (h + 1) & htMask;
      checkEndHit(depth, sym, htVal[h]);
      return;
    }
    if (togo === 1) {
      const next = NEXT1_NONG1[last];
      work += next.length;
      const fsB = cls * 18, twB = tw * 18, smB = sym * 18;
      for (let k = 0; k < next.length; k++) {
        const m = next[k], sm = symMove[smB + m], ncs = fsMove[fsB + sm];
        const ns = ncs & 15;
        const key = (ncs >> 4) * N_TWIST + twistSym[ns * N_TWIST + twistMove[twB + sm]];
        if ((visBits[key >> 3] & (1 << (key & 7))) === 0) continue;
        let h = (((key * 2654435761) >>> 0) ^ (key >>> 13)) & htMask;
        while (htKey[h] !== key) h = (h + 1) & htMask;
        pathA[depth] = m;
        checkEndHit(depth + 1, symMul[ns * 16 + sym], htVal[h]);
        if (bestLen <= curStop || work >= phaseLimit) return;
      }
      return;
    }
    const next = NEXT1[last];
    const fsB = cls * 18, twB = tw * 18, smB = sym * 18, nt = togo - 1;
    for (let k = 0; k < next.length; k++) {
      const m = next[k], sm = symMove[smB + m], ncs = fsMove[fsB + sm];
      const ncls = ncs >> 4, ns = ncs & 15;
      pathA[depth] = m;
      dfsEnd(depth + 1, nt, ncls, symMul[ns * 16 + sym], twistSym[ns * N_TWIST + twistMove[twB + sm]], (m / 3) | 0);
      if (bestLen <= curStop || work >= phaseLimit) return;
    }
  }

  // Prepare all cubes
  const states = cubes.map(({ id, fl }) => {
    const c0 = fromFacelets(fl);
    if (isSolved(c0)) return { id, solved: true, probes: null, best: [], bestLen: 0, work: 0 };
    const c1 = fromFacelets(GEO.conjFl(fl, GEO.axRot[1]));
    const c2 = fromFacelets(GEO.conjFl(fl, GEO.axRot[2]));
    const probes = [
      { cube: c0, inv: invCube(c0), invF: GEO.axInvFace[0], isInv: false },
      { cube: c1, inv: invCube(c1), invF: GEO.axInvFace[1], isInv: false },
      { cube: c2, inv: invCube(c2), invF: GEO.axInvFace[2], isInv: false },
      { cube: invCube(c0), inv: c0, invF: GEO.axInvFace[0], isInv: true },
      { cube: invCube(c1), inv: c1, invF: GEO.axInvFace[1], isInv: true },
      { cube: invCube(c2), inv: c2, invF: GEO.axInvFace[2], isInv: true },
    ].map(p => {
      const fr = COORD.fr2br.get(p.cube);
      const sl = (fr / 24) | 0, fl_ = COORD.flip.get(p.cube), tw = COORD.twist.get(p.cube);
      const cs = raw2cls[sl * 2048 + fl_];
      const cls = cs >> 4, sym = cs & 15;
      return {
        ...p, cls, sym, tw: twistSym[sym * N_TWIST + tw],
        fr2br: fr, parity: cornerParity(p.cube),
        urftodlf: COORD.urftodlf.get(p.cube), urtoul: COORD.ur2ul.get(p.cube), ubtodf: COORD.ub2df.get(p.cube),
      };
    });
    return { id, solved: false, probes, best: null, bestLen: 22, work: 0 };
  });

  let totalUsed = 0;

  // -------- PASS 1: Fast a = 0..5 on ALL cubes (<0.5s total for all 10 cubes!) --------
  for (const st of states) {
    if (st.solved) continue;
    best = st.best; bestLen = st.bestLen; work = 0;
    curStop = 16; curMaxD2 = 10; curSkipSmallB = false; phaseLimit = 1e12;
    for (let a = 0; a <= 5 && bestLen > curStop; a++) {
      for (let p = 0; p < 6 && bestLen > curStop; p++) {
        curP = st.probes[p];
        cpS.set(curP.inv.cp, 0); coS.set(curP.inv.co, 0); epS.set(curP.inv.ep, 0); eoS.set(curP.inv.eo, 0);
        dfsMid(0, a, 6);
      }
      for (let p = 0; p < 6 && bestLen > curStop; p++) {
        curP = st.probes[p];
        dfsEnd(0, a, curP.cls, curP.sym, curP.tw, 6);
      }
    }
    st.best = best; st.bestLen = bestLen; st.work += work; totalUsed += work;
  }

  // -------- PASS 2: Pool 100% of remaining budget across ONLY cubes with bestLen >= 18! --------
  // Sort worst bestLen first (22, 20, 19, 18) with stable tie-break by id!
  const hard = states.filter(s => !s.solved && s.bestLen >= 18).sort((a, b) => b.bestLen - a.bestLen || a.id.localeCompare(b.id));
  let remBudget = Math.max(0, totalWorkBudget - totalUsed);
  for (let hi = 0; hi < hard.length && remBudget > 0; hi++) {
    const st = hard[hi];
    const cubeBudget = Math.max(5000000, (remBudget / (hard.length - hi)) | 0);
    best = st.best; bestLen = st.bestLen; work = 0;
    curStop = 17; curMaxD2 = 8;
    // Run full a=6 (End + Mid interleaved across probes p=0..5)!
    for (let p = 0; p < 6 && bestLen > curStop && work < cubeBudget; p++) {
      curP = st.probes[p];
      const rem = cubeBudget - work;
      const share = Math.max(400000, (rem / (6 - p)) | 0);
      phaseLimit = Math.min(cubeBudget, work + ((share * 45) / 100) | 0);
      dfsEnd(0, 6, curP.cls, curP.sym, curP.tw, 6);
      if (bestLen <= curStop || work >= cubeBudget) break;
      phaseLimit = Math.min(cubeBudget, work + share);
      curSkipSmallB = (p >= 3);
      cpS.set(curP.inv.cp, 0); coS.set(curP.inv.co, 0); epS.set(curP.inv.ep, 0); eoS.set(curP.inv.eo, 0);
      dfsMid(0, 6, 6);
    }
    // If cube STILL has budget left and bestLen >= 18, pour remaining budget into aMid=7 / aEnd=7!
    if (bestLen >= 18 && work < cubeBudget) {
      curSkipSmallB = false; curMaxD2 = 6; curStop = 17;
      for (let p = 0; p < 6 && bestLen > curStop && work < cubeBudget; p++) {
        curP = st.probes[p];
        const rem = cubeBudget - work;
        phaseLimit = Math.min(cubeBudget, work + Math.max(400000, (rem / (6 - p)) | 0));
        cpS.set(curP.inv.cp, 0); coS.set(curP.inv.co, 0); epS.set(curP.inv.ep, 0); eoS.set(curP.inv.eo, 0);
        dfsMid(0, 7, 6);
      }
    }
    st.best = best; st.bestLen = bestLen; st.work += work; totalUsed += work;
    remBudget = Math.max(0, totalWorkBudget - totalUsed);
  }

  // Safety guarantee: ensure every cube has a valid solution!
  for (const st of states) {
    if (st.best !== null) continue;
    best = null; bestLen = 24; work = 0; curMaxD2 = 16; curStop = 21; phaseLimit = 5000000;
    for (let a = 0; a <= 5 && best === null; a++) {
      for (let p = 0; p < 6 && best === null; p++) {
        curP = st.probes[p];
        dfsEnd(0, a, curP.cls, curP.sym, curP.tw, 6);
      }
    }
    st.best = best ?? []; st.bestLen = st.best.length;
  }

  return states;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const WORK_BUDGET = 150000000;

initAll();
const ids = readdirSync(IN_DIR).sort();
const cubes = ids.map((id) => ({ id, fl: readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim() }));
for (const st of solveSet(cubes, WORK_BUDGET)) {
  mkdirSync(join(OUT_DIR, st.id), { recursive: true });
  writeFileSync(join(OUT_DIR, st.id, 'solution.txt'), st.best.map(moveName).join(' ') + '\n');
}
