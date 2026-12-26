// Affine and congruence modular varieties: the verdicts of the profile against direct computations and known facts.
const E = require('../engine.js')(),
  Q = require('../eq.js')();
E.setFinder(Q);
let bad = 0,
  n = 0;
const eq = (what, got, want) => {
  n++;
  if (got !== want) {
    bad++;
    if (bad < 25) console.log('BAD', what, 'got', got, 'expected', want);
  }
};
const V = (A, cap = 5000) => Object.fromEntries(E.run('vprofile', A, { cap }).rows.map((r) => [r.title, r.v]));
const SI = 'Finitely many subdirectly irreducibles',
  CEP = 'Congruence extension property',
  AP = 'Amalgamation property',
  MIN = 'Minimal (equationally complete)',
  DR = 'Directly representable',
  DPC = 'Definable principal congruences',
  FB = 'Finitely based';
let seed = 7;
const rnd = (k) => ((seed = (seed * 48271) % 2147483647), seed % k);
const mk = (name, size, ops) => ({
  name,
  n: size,
  ops: ops.map(([nm, ar, f]) => ({
    name: nm,
    ar,
    t: Array.from({ length: size ** ar }, (_, i) =>
      f(...Array.from({ length: ar }, (_, j) => Math.floor(i / size ** (ar - 1 - j)) % size)),
    ),
  })),
});

/* ---------- random affine algebras ---------- */
// a finite abelian group given by its moduli, with x − y + z and random maps Σ rᵢ(xᵢ) + c
function affine(mod, ars) {
  const size = mod.reduce((a, b) => a * b, 1),
    dec = (x) =>
      mod.map((m) => {
        const r = x % m;
        x = (x - r) / m;
        return r;
      }),
    enc = (v) => v.reduceRight((s, x, i) => s * mod[i] + (((x % mod[i]) + mod[i]) % mod[i]), 0),
    plus = (x, y) => enc(dec(x).map((a, i) => a + dec(y)[i])),
    minus = (x, y) => enc(dec(x).map((a, i) => a - dec(y)[i]));
  // generator i may go to any element whose order divides mod[i]
  const end = () => {
    const im = mod.map((m) => {
      for (;;) {
        const y = rnd(size);
        let s = 0;
        for (let k = 0; k < m; k++) s = plus(s, y);
        if (s === 0) return y;
      }
    });
    return Array.from({ length: size }, (_, x) => {
      let s = 0;
      dec(x).forEach((k, i) => {
        for (let j = 0; j < k; j++) s = plus(s, im[i]);
      });
      return s;
    });
  };
  const ops = [['p', 3, (x, y, z) => plus(minus(x, y), z)]];
  ars.forEach((ar, k) => {
    const r = Array.from({ length: ar }, end),
      c = rnd(3) ? rnd(size) : 0;
    ops.push(['f' + k, ar, (...x) => x.reduce((s, y, i) => plus(s, r[i][y]), c)]);
  });
  return { A: mk('affine ' + mod, size, ops), plus, minus };
}
const groups = [[2], [3], [4], [2, 2], [5]];
for (let k = 0; k < 18; k++) {
  const { A } = affine(groups[k % groups.length], [[1], [2], [1, 1], [0, 2]][rnd(4)]),
    v = V(A),
    P = E.product([A, A]),
    si = E.siMembers(P);
  for (const t of [SI, CEP, AP, 'Surjective epimorphisms', 'Strong amalgamation property', DPC, FB])
    eq(A.name + ' ' + t, v[t], true);
  eq(A.name + ' CEP of the square', !E.cepFail(P), true);
  // semisimple and minimal, looked up in HS(𝔄²)
  if (v.Semisimple)
    eq(
      A.name + ' semisimple',
      si.every((D) => E.isSimple(D)),
      true,
    );
  else
    eq(
      A.name + ' not semisimple',
      si.some((D) => !E.isSimple(D)),
      true,
    );
  const gen = si.map((D) => E.run('inV', D, { B: A, cap: 20000 }).v);
  eq(A.name + ' minimal', v[MIN], gen.includes(null) ? 'undecided' : gen.every((x) => x));
}
// The pushout from the proof: it lies in V(𝔄), contains both algebras, and they meet in the common part only
for (let k = 0; k < 24; k++) {
  const { A, plus, minus } = affine([[2], [3], [4], [2, 2]][k % 4], [[1], [2], [1, 1]][rnd(3)]),
    S = E.subs(A).filter((s) => s.length);
  for (const s of S) {
    const o = s[0],
      in0 = new Set(s.map((x) => minus(x, o))),
      N = A.n,
      cls = new Map(),
      rep = [];
    // pairs (b, c) stand for b + c, with o as zero
    const add = (x, y) => minus(plus(x, y), o);
    const id = (b, c) => cls.get(b * N + c);
    for (let b = 0; b < N; b++)
      for (let c = 0; c < N; c++) {
        if (cls.has(b * N + c)) continue;
        for (const d of in0) cls.set(plus(b, d) * N + minus(c, d), rep.length);
        rep.push([b, c]);
      }
    if (rep.length > 16) continue;
    const at = (op, a) => op.t[a.reduce((q, x) => q * N + x, 0)];
    const W = mk(
      'pushout',
      rep.length,
      A.ops.map((op) => [
        op.name,
        op.ar,
        (...x) => {
          const b = at(
              op,
              x.map((i) => rep[i][0]),
            ),
            c = at(
              op,
              x.map((i) => rep[i][1]),
            ),
            z = at(
              op,
              x.map(() => o),
            );
          return id(b, add(c, minus(plus(o, o), z)));
        },
      ]),
    );
    const left = Array.from({ length: N }, (_, b) => id(b, o)),
      right = Array.from({ length: N }, (_, c) => id(o, c));
    const hom = (h) =>
      A.ops.every((op, j) =>
        op.t.every((y, i) => {
          const a = Array.from({ length: op.ar }, (_, q) => Math.floor(i / N ** (op.ar - 1 - q)) % N);
          return h[y] === W.ops[j].t[a.reduce((q, x) => q * W.n + h[x], 0)];
        }),
      );
    eq('pushout: homomorphisms', hom(left) && hom(right), true);
    eq('pushout: injective', new Set(left).size === N && new Set(right).size === N, true);
    eq('pushout: common part', left.filter((x) => right.includes(x)).length, s.length);
    eq(
      'pushout: agrees on the common part',
      s.every((x) => left[x] === right[x]),
      true,
    );
    eq('pushout in V(𝔄)', E.run('inV', A, { B: W, cap: 20000 }).v, true);
  }
}

/* ---------- groups and rings ---------- */
const perm = (name, gens) => {
  const key = (p) => p.join(),
    mul = (p, q) => q.map((i) => p[i]),
    L = [gens[0].map((_, i) => i)],
    ix = new Map([[key(L[0]), 0]]);
  for (let i = 0; i < L.length; i++)
    for (const g of gens) {
      const x = mul(L[i], g);
      if (!ix.has(key(x))) {
        ix.set(key(x), L.length);
        L.push(x);
      }
    }
  return mk(name, L.length, [
    ['·', 2, (a, b) => ix.get(key(mul(L[a], L[b])))],
    ['inv', 1, (a) => L.findIndex((_, b) => ix.get(key(mul(L[a], L[b]))) === 0)],
    ['e', 0, () => 0],
  ]);
};
const cyc = (m, ...c) => {
  const p = Array.from({ length: m }, (_, i) => i);
  for (const x of c) x.forEach((a, i) => (p[a] = x[(i + 1) % x.length]));
  return p;
};
// Residually small exactly when the Sylow subgroups are abelian (Ol’shanskiĭ). Nonabelian groups never generate a variety with the CEP.
const refl = (m) => Array.from({ length: m }, (_, i) => (m - i) % m),
  rot = (m) =>
    cyc(
      m,
      Array.from({ length: m }, (_, i) => i),
    );
for (const [name, gens, small] of [
  ['D₃', [rot(3), refl(3)], true],
  ['D₄', [rot(4), refl(4)], false],
  ['D₅', [rot(5), refl(5)], true],
  ['D₆', [rot(6), refl(6)], true],
  ['D₇', [rot(7), refl(7)], true],
  ['D₈', [rot(8), refl(8)], false],
  ['A₄', [cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3])], true],
  ['ℤ₃⋊ℤ₄', [cyc(7, [0, 1, 2]), cyc(7, [0, 1], [3, 4, 5, 6])], true],
  ['D₄×ℤ₂', [cyc(6, [0, 1, 2, 3]), cyc(6, [1, 3]), cyc(6, [4, 5])], false],
]) {
  const v = V(perm(name, gens), 2000);
  eq(name + ' residually small', v[SI], small);
  eq(name + ' CEP', v[CEP], false);
  eq(name + ' directly representable', v[DR], false);
  eq(name + ' finitely based', v[FB], true);
}
for (let m = 2; m <= 12; m++) {
  const v = V(perm('ℤ' + m, [rot(m)])),
    pr = [2, 3, 5, 7, 11].includes(m),
    sf = [4, 8, 9, 12].every((x) => x !== m);
  eq('ℤ' + m + ' semisimple', v.Semisimple, sf);
  eq('ℤ' + m + ' minimal', v[MIN], pr);
  eq('ℤ' + m + ' directly representable', v[DR], true);
  eq('ℤ' + m + ' AP', v[AP], true);
}

/* ---------- examples ---------- */
const X = Object.fromEntries(
  Object.values(E.EXL)
    .flat()
    .map((x) => [x[0], x[3]]),
);
eq('CEP of the square of ℤ₄ as a ring', !!E.cepFail(E.product([X['Ring Z₄'](), X['Ring Z₄']()])), true);
eq('Ring ℤ₄ CEP', V(X['Ring Z₄']())[CEP], false);
for (const k of ['M₃', 'N₅', 'M₃,₃', 'Fano plane']) eq(k + ' DPC', V(X[k]())[DPC], false);
for (const k of ['2-element lattice', 'Chain of 4']) eq(k + ' DPC', V(X[k]())[DPC], true);
// Not finitely based in the literature, so never “yes”
for (const k of ['Murskiĭ’s groupoid', 'Lyndon’s groupoid', 'Perkins’ semigroup', 'Polin’s algebra'])
  eq(k + ' finitely based', V(X[k]())[FB], null);
// Implications between the properties
const IMP = [
  [DR, SI],
  [DR, DPC],
  [DR, 'Congruence permutable'],
  ['Strong amalgamation property', AP],
  ['Strong amalgamation property', 'Surjective epimorphisms'],
  ['Transferable injections', CEP],
  ['Equationally definable principal congruences', DPC],
  ['Discriminator variety', 'Semisimple'],
];
for (const [k, f] of Object.entries(X)) {
  const A = f();
  if (A.n > 15) continue;
  const v = V(A, 3000);
  for (const [a, b] of IMP) if (v[a] === true) eq(`${k}: ${a} implies ${b}`, v[b], true);
}
console.log('affine and modular varieties: checks', n, 'bad', bad);
process.exitCode = bad ? 1 : 0;
