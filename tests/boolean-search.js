// Boolean algebras with operators: Kripke frames and cylindric atom structures against known counts, and two programs against each other.
const E = require('../engine.js')(),
  Q = require('../eq.js')(),
  C = require('../core.js')();
E.setFinder(Q);
E.setCore(C);
E.setTick(() => {});
let bad = 0,
  n = 0;
const run = (p) => {
  const out = [];
  E.setEmit((x) => out.push(...x.out));
  const r = E.run('search', null, { base: 'bool', cond: {}, stop: 0, cap: 1500, eqs: [], ...p });
  return { ...r, out };
};
const check = (got, want, what) => {
  n++;
  if (got !== want) {
    bad++;
    console.log('WRONG', what, got, 'instead of', want);
  }
};
const D = [{ name: '◇', ar: 1 }],
  f = [{ name: 'f', ar: 1 }];
// Kripke frames with 1 to 4 points up to isomorphism
const FRAMES = [
  ['all frames: directed graphs with loops', [], [2, 10, 104, 3044]],
  ['T: directed graphs', ['x ≤ ◇x'], [1, 3, 16, 218]],
  ['S4: preorders', ['x ≤ ◇x', '◇◇x = ◇x'], [1, 3, 9, 33]],
  ['S5: partitions', ['x ≤ ◇x', '◇(x∧◇y) = ◇x∧◇y'], [1, 2, 3, 5]],
  ['GL: strict partial orders', ['◇◇x ≤ ◇x', '◇x ≤ ◇(x∧¬◇x)'], [1, 2, 5, 16]],
  ['B: graphs with loops', ['x∧◇y ≤ ◇(y∧◇x)'], [2, 6, 20, 90]],
  ['functions on a set', ['◇¬x = ¬◇x'], [1, 3, 7, 19]],
];
for (const [what, eqs, counts] of FRAMES)
  counts.forEach((v, i) => check(run({ n: 2 << i, ops: D, kind: 'normal', eqs }).classes, v, what));
check(
  run({
    n: 8,
    ops: [
      { name: 'f', ar: 1 },
      { name: 'g', ar: 1 },
    ],
    kind: 'normal',
  }).classes,
  44224,
  'two operators, by Burnside’s lemma',
);
check(run({ n: 8, ops: D, kind: 'normal', eqs: ['x ≤ ◇x', '◇◇x ≠ ◇x'] }).classes, 7, 'T but not S4');
// every unary operation, against a direct count
{
  let c = 0;
  for (let q = 0; q < 256; q++) if (C.isCanon(2, [q & 3, (q >> 2) & 3, (q >> 4) & 3, (q >> 6) & 3])) c++;
  check(run({ n: 4, ops: f, kind: 'any' }).classes, c, 'all f on 4 elements');
}
// cylindric algebras of dimension 2, against their atom structures counted directly
const T = Q.THEORY,
  BOO = new Set(T['Boolean algebras'][0].split('\n')),
  own = (k) => T[k][0].split('\n').filter((l) => !BOO.has(l));
[1, 2, 3, 6].forEach((v, i) =>
  check(
    run({
      n: 2 << i,
      ops: [
        { name: 'c₀', ar: 1 },
        { name: 'c₁', ar: 1 },
        { name: 'd₀₁', ar: 0 },
      ],
      kind: 'normal',
      eqs: own('Cylindric algebras CA₂'),
    }).classes,
    v,
    'CA₂',
  ),
);
[1, 3].forEach((v, i) =>
  check(
    run({
      n: 2 << i,
      ops: [
        { name: ';', ar: 2 },
        { name: 'conv', ar: 1 },
        { name: 'Id', ar: 0 },
      ],
      kind: 'normal',
      eqs: own('Relation algebras'),
    }).classes,
    v,
    'relation algebras',
  ),
);
// two separately written programs for the properties of V(A)
for (const [k, kind] of [
  [4, 'any'],
  [8, 'normal'],
  [8, 'additive'],
])
  for (const cond of [
    { cep: 'y', ap: 'n' },
    { ap: 'y' },
    { es: 'n' },
    { sap: 'y' },
    { ss: 'n' },
    { disc: 'y' },
    { simple: 'y' },
    { si: 'n' },
  ]) {
    E.setCore(null);
    const a = run({ n: k, ops: f, kind, cond }).found;
    E.setCore(C);
    check(run({ n: k, ops: f, kind, cond }).found, a, `${k} elements, ${kind}, ${JSON.stringify(cond)}`);
  }
// a result pasted into the form “From atoms” gives the same algebra
for (const p of [
  { n: 16, ops: D, kind: 'normal', eqs: ['x ≤ ◇x'] },
  { n: 8, ops: f, kind: 'additive' },
  { n: 8, ops: f, kind: 'any', stop: 50 },
])
  for (const B of run(p).out) {
    const A = E.fromAtoms('x', 'abcd'.slice(0, Math.log2(p.n)), B.desc.split('   ').join('\n')),
      t = (X) => JSON.stringify(X.ops.map((o) => [o.name, Array.from(o.t)]));
    check(t(A), t(B), B.desc);
  }
console.log('checks', n, 'bad', bad);
