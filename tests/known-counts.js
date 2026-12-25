// Numbers of groups, semigroups, lattices, rings, bands and loops, and smallest counterexamples, against the known values.
const Q = require('../eq.js')(),
  E = require('../engine.js')();
const G = 'e*x=x\nx^-1*x=e\n(x*y)*z=x*(y*z)',
  L = 'x∧y=y∧x\nx∨y=y∨x\n(x∧y)∧z=x∧(y∧z)\n(x∨y)∨z=x∨(y∨z)\nx∧(x∨y)=x\nx∨(x∧y)=x';
let bad = 0;
const cnt = (name, ax, known) => {
  for (const [n, k] of known) {
    const p = Q.parse(ax, null);
    p.goals = [];
    const L = [];
    const t = Date.now();
    const r = Q.find1(p, n, {
      ms: 120000,
      all: (M) => {
        const w = Q.verify(p, M);
        if (w) {
          bad++;
          console.log('BAD', w);
        }
        const A = { name: '', n, ops: M.ops.map((o) => ({ name: o.name, ar: o.ar, t: o.t })) };
        if (!L.some((B) => E.iso(A, B))) L.push(A);
      },
    });
    const ok = L.length === k && r.done;
    if (!ok) bad++;
    console.log(name, 'order', n, L.length, 'expected', k, ok ? 'ok' : '*** ', r.count, 'raw', Date.now() - t + 'ms');
  }
};
cnt('groups', G, [
  [1, 1],
  [2, 1],
  [3, 1],
  [4, 2],
  [5, 1],
  [6, 2],
  [7, 1],
  [8, 5],
]);
cnt('semigroups', '(x*y)*z=x*(y*z)', [
  [2, 5],
  [3, 24],
  [4, 188],
]);
cnt('lattices', L, [
  [3, 1],
  [4, 2],
  [5, 5],
  [6, 15],
]);
cnt('semilattices', '(x*y)*z=x*(y*z)\nx*y=y*x\nx*x=x', [
  [3, 2],
  [4, 5],
  [5, 15],
]);
cnt('groupoids', 'x*y=x*y', [[2, 10]]);
cnt('comm. idempotent groupoids', 'x*y=y*x\nx*x=x', [[3, 7]]);
cnt('loops', 'e·x=x\nx·e=x\nx\\(x·y)=y\nx·(x\\y)=y\n(y·x)/x=y\n(y/x)·x=y', [
  [4, 2],
  [5, 6],
]);
cnt('idempotent semigroups', '(x*y)*z=x*(y*z)\nx*x=x', [
  [2, 3],
  [3, 10],
  [4, 46],
]);
cnt(
  'commutative rings with… all rings',
  'x+y=y+x\n(x+y)+z=x+(y+z)\n0+x=x\n-x+x=0\n(x*y)*z=x*(y*z)\nx*(y+z)=(x*y)+(x*z)\n(x+y)*z=(x*z)+(y*z)',
  [
    [2, 2],
    [3, 2],
    [4, 11],
  ],
);
console.log('problems', bad);
