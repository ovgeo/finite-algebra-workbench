// Free algebras with defining relations: against the definition worked out naively on random algebras, the two methods for V(𝔄)
// against each other, universal properties, and known presentations.
const E = require('../engine.js')();
const X = {};
for (const l of Object.values(E.EXL)) for (const [k, , , f] of l) X[k] = { ...f(), name: k };
let bad = 0,
  checks = 0;
const ok = (c, m) => {
  checks++;
  if (!c) {
    bad++;
    if (bad < 20) console.log('PROBLEM', m);
  }
};
let seed = 7;
const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff,
  R = (n) => Math.floor(rnd() * n);
const tuples = (n, k) => (k ? tuples(n, k - 1).flatMap((t) => E.range(n).map((x) => [...t, x])) : [[]]);
const at = (n, a) => a.reduce((s, x) => s * n + x, 0);

/* ---------- the definitions, without any of the engine's shortcuts ---------- */
// the value of a term under the values e of the generators, in an algebra whose operations stand in the same order as those of A
const value = (A, D, t, e) =>
  t.v !== undefined
    ? e[t.v]
    : D.ops[A.ops.indexOf(t.o)].t[
        at(
          D.n,
          t.a.map((x) => value(A, D, x, e)),
        )
      ];
const env = (g, v) => Object.fromEntries(g.map((x, i) => [x, v[i]]));
const solutions = (A, D, rel, g) =>
  tuples(D.n, g.length).filter((v) => rel.every((q) => value(A, D, q.l, env(g, v)) === value(A, D, q.r, env(g, v))));
// all tuples of values, over the assignments in V, that terms can have; null when there are more than max
function naive(A, V, k, max) {
  const ix = new Map(),
    l = [],
    add = (v) => {
      const s = v.join();
      if (!ix.has(s)) {
        ix.set(s, l.length);
        l.push(v);
      }
      return ix.get(s);
    };
  const gen = E.range(k).map((j) => add(V.map((v) => v[j])));
  for (let n = -1; n !== l.length;) {
    n = l.length;
    if (n > max) return null;
    for (const o of A.ops)
      for (const a of tuples(n, o.ar))
        add(
          V.map(
            (_, c) =>
              o.t[
                at(
                  A.n,
                  a.map((i) => l[i][c]),
                )
              ],
          ),
        );
  }
  const tab = A.ops.map((o) => ({
    ar: o.ar,
    t: tuples(l.length, o.ar).map((a) =>
      ix.get(
        V.map(
          (_, c) =>
            o.t[
              at(
                A.n,
                a.map((i) => l[i][c]),
              )
            ],
        ).join(),
      ),
    ),
  }));
  return { n: l.length, ops: tab, gen };
}
// the number of blocks of the smallest congruence that contains the pairs
function blocks(F, pairs) {
  const p = E.range(F.n),
    join = (a, b) => {
      if (p[a] === p[b]) return false;
      const x = p[a],
        y = p[b];
      for (let i = 0; i < F.n; i++) if (p[i] === x) p[i] = y;
      return true;
    };
  pairs.forEach(([a, b]) => join(a, b));
  for (let more = true; more;) {
    more = false;
    for (const o of F.ops)
      for (let j = 0; j < o.ar; j++)
        for (const a of tuples(F.n, o.ar)) {
          const b = a.slice();
          b[j] = p[a[j]];
          if (b[j] !== a[j] && join(o.t[at(F.n, a)], o.t[at(F.n, b)])) more = true;
        }
  }
  return new Set(p).size;
}

/* ---------- random algebras ---------- */
const randomTerm = (A, g, d) => {
  const o = d && R(4) ? A.ops[R(A.ops.length)] : null;
  return o
    ? `${o.name}${
        o.ar
          ? '(' +
            E.range(o.ar)
              .map(() => randomTerm(A, g, d - 1))
              .join(', ') +
            ')'
          : ''
      }`
    : g[R(g.length)];
};
let differ = 0,
  none = 0,
  done = 0;
for (let i = 0; i < 1500; i++) {
  const n = 2 + R(2),
    ars = [[2], [1, 1], [2, 1], [2, 0], [1, 0, 0], [3]][R(6)],
    A = {
      name: 'random',
      n,
      ops: ars.map((ar, j) => ({ name: 'fgh'[j], ar, t: E.range(n ** ar).map(() => R(n)) })),
    },
    k = 1 + R(2),
    g = E.genNames(A, k),
    src = E.range(1 + R(2))
      .map(() => `${randomTerm(A, g, 2)} = ${randomTerm(A, g, 2)}`)
      .join('\n'),
    rel = E.relations(A, src, g);
  const F = naive(A, tuples(n, k), k, 30);
  if (!F) continue;
  done++;
  const V = solutions(A, A, rel, g),
    S = V.length ? naive(A, V, k, 1e9).n : 1,
    e = env(g, F.gen),
    Q = blocks(
      F,
      rel.map((q) => [value(A, F, q.l, e), value(A, F, q.r, e)]),
    ),
    r = E.freeRel(A, rel, g, 20000),
    what = `${JSON.stringify(A.ops)} ${src}`;
  ok(r.sat === V.length, `assignments ${r.sat} ${V.length}: ${what}`);
  ok(r.sp.n === S, `SP ${r.sp.n} ${S}: ${what}`);
  ok(r.v.n === Q, `V ${r.v.n} ${Q}: ${what}`);
  if (S !== Q) differ++;
  if (!V.length) none++;
  // what the page shows: the sizes, and two terms that are equal under every assignment that satisfies the relations
  const a = E.run('freeRel', A, { k, src, cap: 20000 });
  ok(S === Q ? a.alg.n === S && !a.rows : a.rows[0].alg.n === S && a.rows[1].alg.n === Q, `answer: ${what}`);
  if (S !== Q) {
    const m = /^For V\(𝔄\), (.*) and (.*) are different elements/.exec(a.lines[2]),
      [q] = E.relations(A, `${m[1]} = ${m[2]}`, g);
    ok(
      V.every((v) => value(A, A, q.l, env(g, v)) === value(A, A, q.r, env(g, v))),
      `the two terms differ: ${what}`,
    );
  }
}
ok(done > 500 && differ > 20 && none > 20, `too few cases: ${done}, ${differ} different, ${none} without assignment`);

/* ---------- the two methods for V(𝔄), and the universal property ---------- */
const two = [
  ['2-element lattice', 3, ['x ≤ y', 'x∧y = y∧z', 'x∨y = z\nx∧y = x']],
  ['N₅', 3, ['x ≤ z', 'x∧y = x∧z, x∨y = x∨z']],
  ['M₃', 3, ['x∨y = x∨z', 'x∧y = z']],
  ['S4, chain of 2', 1, ['◇x = 1', '◇x = ¬□x']],
  ['S4, fork', 1, ['◇x = 1', '□x = 0', 'x = ¬x']],
  ['GL, chain of 3', 1, ['◇x = x', '□x = x']],
  ['Closure operator, no CEP', 1, ['◇x = 1', '◇x = x', '◇◇x = ◇¬x', '◇x = ◇¬x']],
  ['K, one arrow', 1, ['◇x = x', '◇x = 1', '□x = x']],
  ['Heyting chain of 4', 2, ['x → y = y', 'x ≤ y', 'x ∨ (x → 0) = x → x']],
  ['Kleene algebra K₃', 2, null],
  ['p-algebra 𝐁₂', 1, null],
];
let bySI = 0;
for (const [name, k, L] of two) {
  const A = X[name],
    g = E.genNames(A, k),
    un = A.ops.find((o) => o.ar === 1);
  for (const src of L || [
    `${un.name}${un.name.length > 1 || un.name === '′' ? '(x)' : 'x'} = x`.replace(/′\(x\)/, 'x′'),
    'x ∧ x = x',
  ]) {
    const rel = E.relations(A, src, g),
      a = E.freeRel(A, rel, g, 20000, 'quotient'),
      b = E.freeRel(A, rel, g, 20000, 'si'),
      c = E.freeRel(A, rel, g, 20000);
    ok(b.v.n !== null, `${name}: not congruence distributive`);
    if (a.v.n !== null) {
      bySI++;
      ok(a.v.n === b.v.n, `${name}, ${src}: ${a.v.n} as a quotient, ${b.v.n} from the subdirectly irreducibles`);
    }
    ok(c.v.n === b.v.n, `${name}, ${src}: ${c.v.n} and ${b.v.n}`);
  }
}
ok(bySI > 20, `only ${bySI} comparisons of the two methods`);
for (const [name, k, src] of [
  ['D₄', 2, 'x·x = y·y, x·y·x = y'],
  ['D₄', 2, 'x·y = y·x'],
  ['S₃', 2, 'x·x = e, y·y = e'],
  ['Ring Z₄', 1, 'x + x = 0'],
  ['N₅', 3, 'x ≤ z'],
  ['S4, fork', 1, '◇x = 1'],
  ['Weak Kleene WK₃', 2, 'x ∧ y = x'],
  ['Cycle of 6', 2, 's(s(x)) = s(y)'],
]) {
  const A = X[name],
    g = E.genNames(A, k),
    rel = E.relations(A, src, g),
    r = E.run('freeRel', A, { k, src, cap: 20000 }),
    [P, Q] = r.rows ? r.rows.map((x) => x.alg) : [r.alg, r.alg],
    targets = [A, P, Q].filter((D) => D.n <= 12);
  for (const B of [P, Q]) {
    const gi = g.map((x) => B.labels.indexOf(x));
    ok(E.check(B) === null, `${name}: tables`);
    ok(E.sg(B, gi).length === B.n, `${name}: the generators do not generate it`);
    ok(
      rel.every((q) => value(A, B, q.l, env(g, gi)) === value(A, B, q.r, env(g, gi))),
      `${name}: the relations fail`,
    );
    for (const D of B === Q ? targets : [A, P].filter((D) => D.n <= 12)) {
      const H = new Set(E.homs(B, D).map((h) => gi.map((i) => h[i]).join())),
        V = solutions(A, D, rel, g);
      ok(
        H.size === V.length && V.every((v) => H.has(v.join())),
        `${name}, ${src}: ${H.size} homomorphisms and ${V.length} solutions in an algebra with ${D.n} elements`,
      );
    }
  }
  ok(E.run('inV', A, { B: Q, cap: 20000 }).v === true, `${name}: not in V(𝔄)`);
  ok(E.run('inQ', A, { B: P }).v === true, `${name}: not in SP(𝔄)`);
}

/* ---------- known algebras ---------- */
const sizes = (name, k, src) => {
  const A = X[name],
    g = E.genNames(A, k),
    r = E.freeRel(A, E.relations(A, src, g), g, 20000);
  return `${r.sp.n} ${r.v.n}`;
};
for (const [name, k, src, want] of [
  // the quaternion group is in the variety of D₄, but does not embed in a power of D₄
  ['D₄', 2, 'x·x = y·y, x·y·x = y', '4 8'],
  ['Z₆', 1, 'x + x = 0', '2 2'],
  ['Z₆', 2, 'x + x = 0, y + y + y = 0', '6 6'],
  // two elements of order 2 generate a dihedral group; the largest one in the variety of S₃ has order 12
  ['S₃', 2, 'x·x = e, y·y = e', '12 12'],
  ['S₃', 2, 'x·x = e, y·y = e, x·y·x = y·x·y', '6 6'],
  // a Boolean algebra has 2ᵐ elements when m assignments satisfy the relations
  ['Boolean algebra, 2 elements', 2, 'x ∧ y = 0', '8 8'],
  ['Boolean algebra, 4 elements', 3, 'x ∧ y = 0, x ∨ y = z', '8 8'],
  ['Boolean algebra, 2 elements', 2, 'x = ¬x', '1 1'],
  // the distributive lattice freely generated by a chain of 2 points and a single point has 8 elements
  ['2-element lattice', 2, 'x ∧ y = x', '2 2'],
  ['2-element lattice', 3, 'x ≤ y', '8 8'],
  // for modular lattices it is the same one, and for all lattices it has one more element, already in the variety of N₅
  ['M₃', 3, 'x ≤ y', '8 8'],
  ['N₅', 3, 'x ≤ y', '9 9'],
])
  ok(sizes(name, k, src) === want, `${name}, ${src}: ${sizes(name, k, src)} instead of ${want}`);
ok(
  E.iso(
    E.run('freeRel', X['D₄'], { k: 2, src: 'x·x = y·y, x·y·x = y', cap: 20000 }).rows[1].alg,
    X['Quaternion group Q₈'],
  ),
  'not the quaternion group',
);
// without relations, and with relations that always hold, it is the free algebra
for (const name of ['N₅', 'S₃', 'S4, chain of 2', 'Ring Z₄', 'Weak Kleene WK₃'])
  for (const src of ['', 'x = x']) {
    const a = E.run('freeRel', X[name], { k: 2, src, cap: 20000 }),
      b = E.run('free', X[name], { k: 2, cap: 20000 });
    ok(/SP\(𝔄\) and V\(𝔄\) give the same algebra/.test(a.lines.join(' ')), `${name}: ${a.lines.join(' ')}`);
    ok(
      (a.terms || []).length + (a.more || 0) === (b.terms || []).length + (b.more || 0),
      `${name}: not the free algebra`,
    );
  }

/* ---------- what is refused, and the suggested relations ---------- */
for (const [name, src, want] of [
  ['N₅', 'x = a', /a is an element of 𝔄, but not a constant/],
  ['N₅', 'x = z', /z is not a generator/],
  ['N₅', 'x ∧ y', /is not a relation/],
  ['N₅', 'x ≠ y', /is not a relation/],
  ['N₅', 'x = y ⇒ y = x', /is not a relation/],
  ['N₅', 'for all x: x = y', /without “for all”/],
  ['S₃', 'x ≤ y', /needs an operation called ∧/],
]) {
  let m = 'nothing';
  try {
    E.relations(X[name], src, E.genNames(X[name], 2));
  } catch (e) {
    m = e.message;
  }
  ok(want.test(m), `${name}, ${src}: ${m}`);
}
for (const name in X) {
  const A = X[name],
    g = E.genNames(A, 6);
  ok(new Set(g).size === 6 && !g.some((x) => E.op(A, x) || (A.labels || []).includes(x)), `${name}: names ${g}`);
  ok(E.relations(A, E.hints(A).rel, g.slice(0, 2)).length === 1, `${name}: suggestion`);
}
console.log(`relations: checks ${checks}, random algebras ${done}, SP and V differ for ${differ}, problems ${bad}`);
process.exit(bad ? 1 : 0);
