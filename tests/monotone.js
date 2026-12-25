// Monotone operations on Boolean algebras, against direct counting.
const E = require('../engine.js')(),
  Q = require('../eq.js')();
E.setFinder(Q);
E.setCore(require('../core.js')());
E.setTick(() => {});
let bad = 0,
  n = 0;
const S = (k, ops, eqs, kind, cond = {}, ms) => {
    const out = [];
    let last = null;
    E.setEmit((x) => {
      last = x;
      out.push(...x.out);
    });
    E.run('search', null, { n: k, ops, eqs, cond, stop: 0, cap: 1500, base: 'bool', kind, ...(ms ? { ms } : {}) });
    return { ...last, out };
  },
  f = [{ name: 'f', ar: 1 }],
  chk = (w, g, e) => {
    n++;
    if (g !== e) {
      bad++;
      console.log('BAD', w, g, 'expected', e);
    } else console.log('  ', w, g);
  };
// brute force: monotone f on 4 and 8 elements up to permutations of the atoms
const brute = (k, ok) => {
  const N = 1 << k,
    perms = [];
  (function go(p) {
    if (p.length === k) {
      perms.push(p);
      return;
    }
    for (let i = 0; i < k; i++) if (!p.includes(i)) go([...p, i]);
  })([]);
  const img = perms.map((p) =>
      Array.from({ length: N }, (_, x) => p.reduce((m, y, i) => ((x >> i) & 1 ? m | (1 << y) : m), 0)),
    ),
    seen = new Set();
  let c = 0;
  const t = Array(N).fill(0);
  (function go(x) {
    if (x === N) {
      if (!ok(t)) return;
      const key = img
        .map((m) => {
          const s = Array(N);
          for (let y = 0; y < N; y++) s[m[y]] = m[t[y]];
          return s.join();
        })
        .sort()[0];
      if (!seen.has(key)) {
        seen.add(key);
        c++;
      }
      return;
    }
    for (let v = 0; v < N; v++) {
      let good = true;
      for (let i = 0; i < k && good; i++) if ((x >> i) & 1 && t[x ^ (1 << i)] & ~v) good = false;
      if (good) {
        t[x] = v;
        go(x + 1);
      }
    }
  })(0);
  return c;
};
for (const k of [1, 2, 3]) {
  const r = S(1 << k, f, [], 'monotone');
  chk(
    `monotone on ${1 << k}`,
    r.classes,
    brute(k, () => true),
  );
  if (!r.complete) chk('complete', false, true);
}
chk(
  'closure operators on 8',
  S(8, f, ['x ≤ f(x)', 'f(f(x)) = f(x)'], 'monotone').classes,
  brute(3, (t) => t.every((y, x) => (x & y) === x && t[y] === y)),
);
chk(
  'monotone, not additive on 4',
  S(4, f, ['f(x ∨ y) ≠ f(x) ∨ f(y)'], 'monotone').classes,
  brute(2, (t) => t.some((_, x) => t.some((_, y) => t[x | y] !== (t[x] | t[y])))),
);
// the same through an equation with any operation
chk(
  'same by an equation on 4',
  S(4, f, ['f(x) ≤ f(x ∨ y)'], 'any').classes,
  brute(2, () => true),
);
chk(
  'two monotone on 4',
  S(
    4,
    [
      { name: 'f', ar: 1 },
      { name: 'g', ar: 1 },
    ],
    ['f(g(x)) = x'],
    'monotone',
  ).classes,
  S(
    4,
    [
      { name: 'f', ar: 1 },
      { name: 'g', ar: 1 },
    ],
    ['f(g(x)) = x', 'f(x) ≤ f(x ∨ y)', 'g(x) ≤ g(x ∨ y)'],
    'any',
  ).classes,
);
chk(
  'binary monotone on 4, commutative',
  S(4, [{ name: 'g', ar: 2 }], ['g(x,y) = g(y,x)', 'g(x,1) = x'], 'monotone').classes,
  S(4, [{ name: 'g', ar: 2 }], ['g(x,y) = g(y,x)', 'g(x,1) = x', 'g(x,y) ≤ g(x ∨ z, y)'], 'any').classes,
);
{
  const r = S(16, f, ['x ≤ f(x)', 'f(f(x)) = f(x)'], 'monotone', {}, 20000);
  console.log('   closure operators on 16:', r.classes, 'complete', r.complete);
  n++;
  if (
    !r.out.slice(0, 60).every((B) => {
      const t = B.ops[5].t;
      return t.every((y, x) => (x & y) === x && t[y] === y && t.every((z, w) => (x & w) !== x || (y & z) === y));
    })
  ) {
    bad++;
    console.log('BAD 16');
  }
}
console.log('checks', n, 'bad', bad);
