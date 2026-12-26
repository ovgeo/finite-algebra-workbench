// Operations given by values, formulas or properties, the laws shown for them, and homomorphisms against a direct search through all maps.
const E = require('../engine.js')();
E.setFinder(require('../eq.js')());
let first = null;
E.setEmit((o) => {
  if (!first && o.out && o.out.length) first = o.out[0];
});
let n = 0,
  bad = 0;
const no = (...x) => {
  bad++;
  console.log('BAD', ...x);
};
// with conditions: the first algebra that is found, which has the smallest values
const make = (at, s) => {
  const P = E.atomPlan('t', at, s);
  if (P.alg) return P.alg;
  first = null;
  const r = E.RUN.search(null, { base: 'atoms', atoms: at, plan: P.plan });
  if (!first) throw new Error(r.clash.join('; '));
  return first;
};
const go = (at, s) => {
  try {
    const X = make(at, s);
    return X.ops
      .slice(5)
      .map((o) => o.name + '/' + o.ar + ' ' + [...o.t].map((v) => X.labels[v]).join(' '))
      .join(' | ');
  } catch (e) {
    return 'ERR ' + e.message;
  }
};
const is = (at, s, w) => {
  n++;
  const g = go(at, s);
  if (w instanceof RegExp ? !w.test(g) : g !== w) no(JSON.stringify(s), '→', g, 'expected', w);
};
is('ab', 'f(x) = ¬x', 'f/1 1 b a 0');
is('ab', 'f(x) = \\neg x \\vee a', 'f/1 1 1 a a');
is('ab', 'f(x) = 1\nf(0) = 0', 'f/1 0 1 1 1');
is('ab', 'f(0) = 0\nf(x) = 1', 'f/1 0 1 1 1');
is('ab', '$f(x) = x \\wedge b$', 'f/1 0 0 b b');
is('ab', 'f(x) = ¬x ∧ (a ∨ b)', 'f/1 1 b a 0');
is('ab', 'f(a) = ¬b', 'f/1 0 a 0 0');
is('ab', 'f(x,y) = x ∧ ¬y', 'f/2 0 0 0 0 a 0 a 0 b b 0 0 1 b a 0');
is('ab', 'f(x,x) = x', 'f/2 0 0 0 0 0 a 0 0 0 0 b 0 0 0 0 1');
is('ab', 'f(x,y) = x ∨ y\nf(x,0) = 0', 'f/2 0 a b 1 0 a 1 1 0 1 b 1 0 1 1 1');
is('ab', '◇: a→ab, b→b\n□(x) = ¬◇¬x', '◇/1 0 a 1 1 | □/1 0 0 b 1');
is('ab', '\\Diamond: a \\to ab, b \\to b\n\\Box(x) = \\neg \\Diamond \\neg x', '◇/1 0 a 1 1 | □/1 0 0 b 1');
is('abc', 'f(x) = x ∨ bc', 'f/1 bc 1 bc 1 bc 1 bc 1');
is('ab', 'f is additive\nf(a) = b\nf(b) = ab', 'f/1 0 b 1 1');
is('ab', 'f is monotone\nf(a) = b', 'f/1 0 b 0 b');
is('abc', 'f is monotone\nf(a) = b, f(bc) = c', 'f/1 0 b 0 b 0 b c 1'.replace('c 1', 'c bc'));
is('ab', 'f(0) = a\nf is additive', 'f/1 a a a a');
is('ab', 'f \\text{ is monotone}\nf(ab) = a', 'f/1 0 0 0 a');
is('ab', 'f is additive\nf(a) = b\nf(ab) = a', /^ERR f\(a\) = b; f\(1\) = a; f is additive$/);
is('ab', 'f is additive\nf(0)=a\nf(b)=b', /^ERR f\(0\) = a; f\(b\) = b; f is additive$/);
is('ab', 'f is monotone\nf(a) = b\nf(ab) = a', /^ERR f\(a\) = b; f\(1\) = a; f is monotone$/);
is('ab', 'f is nice', /additive.*monotone/);
is('ab', 'f(x) = g(x)', /g/);
is('ab', 'f(x) = y', /neither an atom nor a variable/);
is('ab', 'f(x) = x ∨ a ∧ b', /brackets/);
is('ab', 'f(x) = x ∨', /missing|Cannot/);
is('ab', 'e = ¬a', 'e/0 b');
is('ab', 'e = a ∨ b', 'e/0 1');
is('ab', 'f = 0 b a 1', 'f/1 0 b a 1');
is('ab', 'f(a) = b\nf(a) = a', /two different/);
is('ab', 'f(a) = b\nf(a) = b', 'f/1 0 b 0 0');
is('ab', 'f(a,b) = a\nf is additive', 'f/2 0 0 0 0 0 0 a a 0 0 0 0 0 0 a a');
is('ab', 'f(a) = b\nf is commutative', /two arguments/);
is('ab', 'f = 0 0 0 0 | 0 a 0 a | 0 0 b b | 0 a b 1', 'f/2 0 0 0 0 0 a 0 a 0 0 b b 0 a b 1');
// conditions are recognised, however they are written
for (const s of [
  'f(f(x)) = f(x)',
  'f is idempotent',
  'f(x) = f(f(x))',
  '\\forall x: f(f(x)) = f(x)',
  'ffx = fx',
  'f(f(x)) \\approx f(x)',
  'f \\text{ is idempotent}',
])
  is('ab', s, 'f/1 0 0 0 0');
for (const s of [
  'x ≤ y ⇒ f(x) ≤ f(y)\nf(a) = a',
  'if x ≤ y then f(x) ≤ f(y)\nf(a) = a',
  'x \\leq y \\implies f(x) \\leq f(y)\nf(a) = a',
  'x <= y => f(x) <= f(y)\nf(a) = a',
  'f(x) ≤ f(x ∨ y)\nf(a) = a',
  'f is order-preserving\nf(a) = a',
  'f(y) ≥ f(x ∧ y)\nf(a) = a',
])
  is('ab', s, 'f/1 0 a 0 a');
is('ab', 'f(x) ≤ c', /neither an atom/);
is('ab', 'f(a) = b\ne = f(a)', 'f/1 0 b 0 0 | e/0 b');
is('ab', 'g(x) = f(x)\nf(a) = b', /Put the lines for f first/);

is('abc', 'f(ab) = c', 'f/1 0 0 0 c 0 0 0 0');
is('eaăb', 'conv: e→e, a→ă, ă→a, b→b', /^conv\/1/);
is('fgh', 'k(x) = x ∨ f', 'k/1 f f fg fg fh fh 1 1');
is('fgh', 'f(x) = ¬x', /^f\/1/);
// random ones have the property they are asked for, and the laws shown match a direct check
const rows = (X) =>
  Object.fromEntries(
    E.run('overview', X, { cap: 500 })
      .groups.find((g) => g.h === 'Operations')
      .rows.map(([k, v]) => [k.split(' ')[0], v]),
  );
for (let i = 0; i < 120; i++) {
  const kind = ['', 'additive', 'monotone'][i % 3],
    at = i % 2 ? 'abc' : 'ab',
    X = E.fromAtoms('t', at, 'f = random ' + kind),
    f = X.ops[5].t,
    N = X.n,
    le = (x, y) => (x & y) === x;
  let add = true,
    mon = true,
    mul = true,
    ant = true;
  for (let x = 0; x < N; x++)
    for (let y = 0; y < N; y++) {
      if (f[x | y] !== (f[x] | f[y])) add = false;
      if (f[x & y] !== (f[x] & f[y])) mul = false;
      if (le(x, y) && !le(f[x], f[y])) mon = false;
      if (le(x, y) && !le(f[y], f[x])) ant = false;
    }
  n++;
  if ((kind === 'additive' && !add) || (kind === 'monotone' && !mon)) no('random', kind, f);
  const s = rows(X).f.split(', '),
    h = (w) => s.includes(w),
    Id = f.every((y, x) => y === x);
  if (!Id && ![...f].every((y, x) => y === ((N - 1) ^ x))) {
    if (
      h('additive') !== add ||
      h('multiplicative') !== mul ||
      h('monotone') !== (mon && !add && !mul) ||
      h('not monotone') !== (!mon && !ant) ||
      h('not additive') !== (mon && !add) ||
      h('antitone') !== (ant && !mon) ||
      h('f(0) = 0') !== (f[0] === 0) ||
      h('f(1) = 1') !== (f[N - 1] === N - 1) ||
      h('x ≤ f(x)') !== f.every((y, x) => le(x, y)) ||
      h('f(f(x)) = f(x)') !== f.every((y) => f[y] === f[f[y]] && f[y] === y)
    )
      no('laws', [...f], s);
  }
}
console.log('  laws shown:', JSON.stringify(rows(make('ab', '◇: a→ab, b→b\nf is monotone\nf(ab) = a\ng(x) = ¬x ∨ a'))));
for (const [g, k] of [
  ['Groups, rings', 'S₃'],
  ['Heyting', 'Heyting chain of 4'],
  ['Cylindric, relational', 'All relations on 2 points'],
  ['Boolean and modal', 'S5, cluster of 3'],
  ['Many-valued', 'MV-chain Ł₃'],
])
  console.log('  ', k, JSON.stringify(rows(E.EXL[g].find((x) => x[0] === k)[3]())));
// homomorphisms: against a direct search through all maps
const all = Object.values(E.EXL)
    .flat()
    .filter((x) => x[1] <= 5)
    .map((x) => ({ ...x[3](), name: x[0] })),
  sig = (A) => A.ops.map((o) => o.ar).join();
let cnt = [0, 0];
for (const A of all)
  for (const B of all) {
    if (sig(A) !== sig(B) || B.n ** A.n > 4000) continue;
    const H = [];
    for (let c = 0; c < B.n ** A.n; c++) {
      const h = [];
      let r = c;
      for (let i = 0; i < A.n; i++) {
        h.push(r % B.n);
        r = (r / B.n) | 0;
      }
      if (
        A.ops.every((o, oi) => {
          for (let q = 0; q < o.t.length; q++) {
            let z = q,
              p = 0,
              w = 1;
            for (let j = 0; j < o.ar; j++) {
              p += h[z % A.n] * w;
              w *= B.n;
              z = (z / A.n) | 0;
            }
            if (h[o.t[q]] !== B.ops[oi].t[p]) return false;
          }
          return true;
        })
      )
        H.push(h);
    }
    for (let t = 0; t < 3; t++) {
      const vals = Array.from({ length: 1 + (t % 2) }, () => [(Math.random() * A.n) | 0, (Math.random() * B.n) | 0]);
      if (H.length && t < 2) {
        const h = H[(Math.random() * H.length) | 0];
        vals.forEach((v) => (v[1] = h[v[0]]));
      }
      const want = H.filter((h) => vals.every(([x, y]) => h[x] === y)).length,
        r = E.run('hom', A, { B, vals });
      n++;
      cnt[want ? 1 : 0]++;
      if (r.v !== want > 0 || (want && r.terms.length + (r.more || 0) !== want))
        no('hom', A.name, B.name, vals, r, 'expected', want);
    }
  }
console.log('  homomorphisms: extend', cnt[1], 'do not', cnt[0]);
console.log('checks', n, 'bad', bad);
