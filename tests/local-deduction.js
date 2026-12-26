// The local deduction theorem, Post and Halldén completeness and the reader’s own connective, checked against their definitions.
const E = require('../engine.js')();
E.setFinder(require('../eq.js')());
E.setCore(require('../core.js')());
const { range, homs, product, subAlg, sg, parseTerm, evalT } = E;
let bad = 0,
  checks = 0,
  seed = 11;
const rnd = (k) => {
  seed = (seed * 1103515245 + 12345) & 0x7fffffff;
  return (seed >> 8) % k;
};
const ok = (c, m) => {
  checks++;
  if (!c) {
    bad++;
    console.log('BAD', m);
  }
};
const all = new Map(
    Object.values(E.EXL)
      .flat()
      .map((x) => [x[0], x[3]]),
  ),
  pure = (A) => ({
    name: A.name || 'A',
    n: A.n,
    ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: Array.from(o.t) })),
  }),
  row = (r, t) => r.rows.find((x) => x.title === t),
  logic = (A, D, x = {}) => E.run('logic', A, { D, conn: '∇', cap: 6000, k: 1, s: 1, ...x });
const value = (A, s, x, y) => evalT(A, parseTerm(A, s).t, { x, y });
// Each verdict “yes” is tried on random models: 𝔅 is a subalgebra of a power of 𝔄, and its homomorphisms to 𝔄 are the models of Γ.
const seen = { true: 0, false: 0, null: 0 };
function local(A, des, times) {
  const r = logic(A, des),
    x = row(r, 'Local deduction theorem'),
    ded = row(r, 'Deduction theorem'),
    D = range(A.n).map((i) => des.includes(i));
  if (x.v === 'na') return 'na';
  seen[x.v]++;
  ok(!(ded.v === true && x.v !== true), `${A.name}: the deduction theorem implies the local one`);
  if (x.v === true && ded.v !== true && x.terms.length) {
    const F = x.terms.map((l) =>
      l
        .replace(/^Set \d+: /, '')
        .slice(1, -1)
        .split(/, (?![^(]*\))/),
    );
    const tab = F.map((I) => range(A.n * A.n).map((c) => I.every((t) => D[value(A, t, (c / A.n) | 0, c % A.n)])));
    for (const T of tab)
      ok(
        T.every((v, c) => !v || !D[(c / A.n) | 0] || D[c % A.n]),
        `${A.name}: a set does not carry truth from x to y`,
      );
    for (let i = 0; i < times; i++) {
      const m = 1 + rnd(3),
        P = product(Array(m).fill(A)),
        G = sg(P, [rnd(P.n), rnd(P.n), ...(rnd(2) ? [rnd(P.n)] : [])]),
        B = subAlg(P, G),
        H = homs(B, A),
        p = rnd(B.n),
        q = rnd(B.n),
        ent = H.every((h) => !D[h[p]] || D[h[q]]),
        works = tab.some((T) => H.every((h) => T[h[p] * A.n + h[q]]));
      ok(ent === works, `${A.name}: entailment ${ent}, sets ${works}`);
    }
  }
  return x.v;
}
const Z = (n) => ({
  name: `Z${n}`,
  n,
  ops: [
    { name: '+', ar: 2, t: range(n * n).map((c) => (((c / n) | 0) + (c % n)) % n) },
    { name: 'neg', ar: 1, t: range(n).map((x) => (n - x) % n) },
    { name: '0', ar: 0, t: [0] },
  ],
});
// abelian groups: Γ, φ ⊨ ψ holds exactly when ψ − c·φ follows from Γ for some number c
for (const n of [2, 3, 4, 5]) {
  const x = row(logic(Z(n), [0]), 'Local deduction theorem');
  ok(x.v === true, `Z${n} has a local deduction theorem`);
  ok(row(logic(Z(n), [0]), 'Deduction theorem').v === false, `Z${n} has no deduction theorem`);
  ok(x.terms.length === n || n === 4, `Z${n}: ${x.terms.length} sets`);
}
for (const n of [2, 3, 4]) local(Z(n), [0], 60);
for (const name of ['S₃', 'Quaternion group Q₈', 'MV-chain Ł₃']) {
  const A = pure(all.get(name)());
  const L = E.range(A.n).map((x) => (all.get(name)().labels || [])[x] ?? String(x));
  const e = /group|S₃/.test(name)
    ? (A.ops.find((o) => o.ar === 0)?.t[0] ?? 0)
    : L.indexOf('1') >= 0
      ? L.indexOf('1')
      : A.n - 1;
  console.log(name, local(A, [e], 20));
}
// random algebras with 2 and 3 elements
for (let i = 0; i < 120; i++) {
  const n = 2 + (i % 2),
    A = {
      name: `random ${i}`,
      n,
      ops: [
        { name: '·', ar: 2, t: range(n * n).map(() => rnd(n)) },
        ...(rnd(2) ? [{ name: 'f', ar: 1, t: range(n).map(() => rnd(n)) }] : []),
      ],
    };
  local(A, [rnd(n)], 12);
}
console.log('verdicts on the local deduction theorem', JSON.stringify(seen));

// Post and Halldén completeness against all formulas in 2 variables, on random algebras with ∨
let post = 0,
  hall = 0;
for (let i = 0; i < 150; i++) {
  const n = 2 + (i % 2),
    A = {
      name: `random ${i}`,
      n,
      ops: [
        { name: '∨', ar: 2, t: range(n * n).map((c) => Math.max((c / n) | 0, c % n)) },
        { name: 'f', ar: 1, t: range(n).map(() => rnd(n)) },
        ...(rnd(2) ? [{ name: 'g', ar: 1, t: range(n).map(() => rnd(n)) }] : []),
      ],
    };
  if (rnd(2)) A.ops[0].t = range(n * n).map(() => rnd(n));
  const des = [rnd(n)],
    D = range(n).map((x) => des.includes(x)),
    r = logic(A, des),
    F = new Map(),
    V = range(n * n);
  let todo = [V.map((c) => (c / n) | 0), V.map((c) => c % n)];
  for (const v of todo) F.set(v.join(), v);
  for (let on = true; on;) {
    on = false;
    const l = [...F.values()];
    for (const o of A.ops)
      for (const a of l)
        for (const b of o.ar === 2 ? l : [a]) {
          const v = V.map((c) => (o.ar === 2 ? o.t[a[c] * n + b[c]] : o.t[a[c]]));
          if (!F.has(v.join())) {
            F.set(v.join(), v);
            on = true;
          }
        }
    if (F.size > 1200) break;
  }
  if (F.size > 1200) continue;
  const no = [...F.values()].filter((v) => !v.every((x) => D[x])),
    subsets = range(1 << n)
      .slice(1)
      .map((m) => range(n).filter((x) => (m >> x) & 1))
      .filter((s) =>
        A.ops.every((o) =>
          s.every((a) => (o.ar === 1 ? s.includes(o.t[a]) : s.every((b) => s.includes(o.t[a * n + b])))),
        ),
      )
      .filter((s) => s.some((x) => !D[x])),
    pc = !no.some((v) => subsets.some((s) => s.every((a) => s.every((b) => D[v[a * n + b]])))),
    hc = !no.some((v) => no.some((w) => v.every((x) => w.every((y) => D[A.ops[0].t[x * n + y]]))));
  const x = row(r, 'Post complete').v,
    y = row(r, 'Halldén complete').v;
  // a subset of a 3-element algebra needs at most 2 generators unless the whole of it does
  if (x !== null && (!x || pc)) ok(x === pc || (x === false && !pc), `${A.name}: Post ${x} ${pc}`);
  if (x === true) ok(pc, `${A.name}: Post complete, but a formula shows that it is not`);
  if (!pc) ok(x === false, `${A.name}: Post ${x}, should be no`);
  if (y === true) ok(hc, `${A.name}: Halldén complete, but two formulas show that it is not`);
  if (!hc) ok(y === false, `${A.name}: Halldén ${y}, should be no`);
  post += x === false;
  hall += y === false;
}
console.log(`random algebras that fail: Post ${post}, Halldén ${hall}`);
ok(post > 5 && hall > 5, 'both answers occur');

// the reader’s own connective
{
  const B = pure(all.get('Boolean algebra, 2 elements')()),
    q = (own) => row(logic(B, [1], { own }), 'Your own connective ⇝ is a deduction term').v,
    ip = (own) => row(logic(B, [1], { own }), 'Interpolation for ⇝').v;
  ok(q('¬x ∨ y') === true, 'classical implication is a deduction term');
  ok(q('x ∧ y') === false, 'conjunction is not');
  ok(q('y') === false, 'a projection is not');
  ok(ip('¬x ∨ y') === true, 'interpolation for classical implication');
  let e = '';
  try {
    logic(B, [1], { own: 'x ∨ ∨' });
  } catch (x) {
    e = x.message;
  }
  ok(e, 'a term that cannot be read is refused');
}
console.log(`local deduction, Post, Halldén: checks ${checks} bad ${bad}`);
process.exit(bad ? 1 : 0);
