// Random conditions for a new algebra: the number of ways to fill in the open values, the algebras listed, the conditions reported as excluding each other, and what carries over to V(𝔄), all against brute force.
// Conditions in “From atoms”, checked by brute force: random conditions as trees, their own evaluator on bit masks, all tables tried one by one.
const E = require('../engine.js')(),
  Q = require('../eq.js')();
E.setFinder(Q);
E.setCore(require('../core.js')());
let out = [];
E.setEmit((o) => o.out && out.push(...o.out));
const tally = {};
let seed = +(process.argv[2] || 5);
const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff,
  R = (n) => (rnd() * n) | 0,
  pick = (l) => l[R(l.length)];
let bad = 0,
  n0 = 0;
const chk = (ok, m) => {
  n0++;
  if (!ok) {
    bad++;
    if (bad < 15) console.log('BAD', m);
  }
};
const perms = (k) => {
  const r = [];
  const go = (p) => {
    if (p.length === k) {
      r.push(p);
      return;
    }
    for (let i = 0; i < k; i++) if (!p.includes(i)) go([...p, i]);
  };
  go([]);
  return r;
};
// V(𝔄): an if-then condition in x alone holds in V(𝔄) iff it holds in all quotients of the free algebra on x, here built by hand inside 𝔄^𝔄
function inV(f, c) {
  const B = E.fromAtoms('T', 'ab', `f = ${f.map((x) => ['0', 'a', 'b', '1'][x]).join(' ')}`),
    I = E.carry(B, c.s);
  const L = [[0, 1, 2, 3].slice()],
    ix = new Map([[L[0].join(), 0]]);
  const add = (v) => {
    const s = v.join();
    if (!ix.has(s)) {
      ix.set(s, L.length);
      L.push(v);
    }
    return ix.get(s);
  };
  add([0, 0, 0, 0]);
  for (let i = 0; i < L.length; i++) {
    add(L[i].map((x) => 3 - x));
    add(L[i].map((x) => f[x]));
    for (let j = 0; j <= i; j++) add(L[i].map((x, z) => x | L[j][z]));
  }
  const ev = (t) =>
      t.v
        ? 0
        : 'e' in t
          ? ix.get([t.e, t.e, t.e, t.e].join())
          : t.f === 'f'
            ? ix.get(L[ev(t.a)].map((x) => f[x]).join())
            : t.f === '¬'
              ? ix.get(L[ev(t.a)].map((x) => 3 - x).join())
              : (
                  (a) => (b) =>
                    ix.get(L[a].map((x, z) => (t.f === '∨' ? x | L[b][z] : x & L[b][z])).join())
                )(ev(t.a))(ev(t.b)),
    up = L.map((_, i) => i),
    find = (i) => {
      while (up[i] !== i) i = up[i] = up[up[i]];
      return i;
    },
    Qe = [];
  const two = (l) => {
    const a = ev(l.l),
      b = ev(l.r);
    return l.o === '=' ? [a, b] : [ix.get(L[a].map((x, z) => x & L[b][z]).join()), a];
  };
  for (const p of c.p) Qe.push(two(p));
  while (Qe.length) {
    const [a, b] = Qe.pop();
    if (find(a) === find(b)) continue;
    up[find(a)] = find(b);
    Qe.push(
      [ix.get(L[a].map((x) => 3 - x).join()), ix.get(L[b].map((x) => 3 - x).join())],
      [ix.get(L[a].map((x) => f[x]).join()), ix.get(L[b].map((x) => f[x]).join())],
    );
    for (let j = 0; j < L.length; j++)
      Qe.push([ix.get(L[a].map((x, z) => x | L[j][z]).join()), ix.get(L[b].map((x, z) => x | L[j][z]).join())]);
  }
  const [a, b] = two(c.c),
    yes = find(a) === find(b);
  tally[yes] = (tally[yes] || 0) + 1;
  chk(I.ok && I.v === yes, `${c.s} in V: f = ${f}, page ${I.v}, free algebra ${yes}`);
}
function world(k) {
  const N = 1 << k,
    at = 'abcd'.slice(0, k),
    nm = (x) => (x === 0 ? '0' : x === N - 1 ? '1' : [...at].filter((_, i) => (x >> i) & 1).join('')),
    PM = perms(k).map((p) =>
      Array.from({ length: N }, (_, x) => p.reduce((m, y, i) => ((x >> i) & 1 ? m | (1 << y) : m), 0)),
    );
  let only = false;
  const term = (d, el) => {
    const r = rnd();
    if (d <= 0 || r < 0.25)
      return only && rnd() < 0.35
        ? { e: rnd() < 0.7 ? 0 : N - 1 }
        : el && rnd() < 0.3
          ? { e: R(N) }
          : { v: only ? 'x' : pick(['x', 'y']) };
    if (r < 0.62) return { f: 'f', a: term(d - 1, el) };
    if (r < 0.7) return { f: '¬', a: term(d - 1, el) };
    return { f: pick(['∨', '∧']), a: term(d - 1, el), b: term(d - 1, el) };
  };
  const say = (t) =>
    t.v ||
    ('e' in t
      ? nm(t.e).length > 1 && rnd() < 0.5
        ? `(${[...nm(t.e)].join('∨')})`
        : nm(t.e)
      : t.f === 'f'
        ? `f(${say(t.a)})`
        : t.f === '¬'
          ? `¬${t.a.v || ('e' in t.a && nm(t.a.e).length === 1) ? say(t.a) : `(${say(t.a)})`}`
          : `(${say(t.a)} ${t.f} ${say(t.b)})`);
  const val = (t, f, s) =>
    t.v
      ? s[t.v]
      : 'e' in t
        ? t.e
        : t.f === 'f'
          ? f[val(t.a, f, s)]
          : t.f === '¬'
            ? N - 1 - val(t.a, f, s)
            : t.f === '∨'
              ? val(t.a, f, s) | val(t.b, f, s)
              : val(t.a, f, s) & val(t.b, f, s);
  const lit = (d, el) => ({ l: term(d, el), r: term(d - 1, el), o: pick(['=', '=', '≤', '≤', '≠']) }),
    sl = (l) => `${say(l.l)} ${l.o} ${say(l.r)}`,
    hl = (l, f, s) => {
      const a = val(l.l, f, s),
        b = val(l.r, f, s);
      return l.o === '=' ? a === b : l.o === '≤' ? (a & ~b) === 0 : a !== b;
    };
  const cond = () => {
    only = rnd() < 0.4;
    const el = !only && rnd() < 0.25,
      p = !only && rnd() < 0.5 ? [] : rnd() < 0.8 ? [lit(1, el)] : [lit(1, el), lit(1, el)],
      c = lit(2, el);
    return { p, c, s: p.length ? `${p.map(sl).join(', ')} ⇒ ${sl(c)}` : sl(c) };
  };
  const holds = (q, f) => {
    const all = [];
    for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) all.push({ x, y });
    if (!q.p.length && q.c.o === '≠') return all.some((s) => hl(q.c, f, s));
    return all.every((s) => !q.p.every((p) => hl(p, f, s)) || hl(q.c, f, s));
  };
  return { N, at, nm, cond, holds, PM };
}
for (let r = 0; r < +(process.argv[3] || 400); r++) {
  const k = r % 5 === 0 ? 1 : 2,
    W = world(k),
    { N } = W;
  const C = Array.from({ length: 1 + R(3) }, W.cond).filter(
      (c) => !/^f\(x\) = (?!.*f\()/.test(c.s) && !/^f\(y\) = (?!.*f\()/.test(c.s),
    ),
    giv = {};
  if (!C.length) continue;
  if (rnd() < 0.6) for (let i = 0; i < 1 + R(2); i++) giv[R(N)] = R(N);
  const text = [...C.map((c) => c.s), ...Object.entries(giv).map(([a, b]) => `f(${W.nm(+a)}) = ${W.nm(b)}`)]
    .sort(() => rnd() - 0.5)
    .join('\n');
  let P;
  try {
    P = E.atomPlan('T', W.at, text);
  } catch (e) {
    chk(false, `${JSON.stringify(text)} ${e.message}`);
    continue;
  }
  if (P.alg) {
    chk(!C.length, text + ' ready');
    continue;
  }
  if (!P.plan.open.some((o) => o[0] === 'f') && !/f\(/.test(text)) continue;
  const uses = /f\(/.test(text);
  let ways = 0;
  const T = new Set();
  for (let c = 0; c < N ** N; c++) {
    const f = [];
    let q = c;
    for (let i = 0; i < N; i++) {
      f.push(q % N);
      q = (q / N) | 0;
    }
    if (!Object.entries(giv).every(([a, b]) => f[a] === b) || !C.every((c) => W.holds(c, f))) continue;
    ways++;
    let b = null;
    for (const m of W.PM) {
      const g = [];
      for (let x = 0; x < N; x++) g[m[x]] = m[f[x]];
      const s = g.join();
      if (b === null || s < b) b = s;
    }
    T.add(b);
  }
  out = [];
  let q;
  try {
    q = E.RUN.search(null, { base: 'atoms', atoms: W.at, plan: P.plan, stop: 1000, ms: 20000 });
  } catch (e) {
    q = { err: e.message };
  }
  if (q.err) {
    chk(ways === 0 && /With these values/.test(q.err), `${JSON.stringify(text)} ${q.err}, brute force ${ways}`);
    continue;
  }
  chk(
    q.complete && q.ways === ways && q.types === T.size,
    `${JSON.stringify(text)} ${q.ways}/${q.types} ${q.complete}, brute force ${ways}/${T.size}`,
  );
  chk(
    out.length === q.types &&
      out.every((B) => {
        const f = B.ops.find((o) => o.name === 'f').t;
        return C.every((c) => W.holds(c, f)) && Object.entries(giv).every(([a, b]) => f[a] === b);
      }),
    `${JSON.stringify(text)} listed algebra`,
  );
  // the clash is a clash, and nothing in it can be left out
  if (q.clash && q.least) {
    const parts = text.split('\n'),
      sat = (l) => {
        const cs = C.filter((c) => l.includes(c.s.replace(/\s+/g, ' '))),
          gs = Object.entries(giv).filter(([a, b]) => l.includes(`f(${W.nm(+a)}) = ${W.nm(b)}`));
        for (let c = 0; c < N ** N; c++) {
          const f = [];
          let q = c;
          for (let i = 0; i < N; i++) {
            f.push(q % N);
            q = (q / N) | 0;
          }
          if (gs.every(([a, b]) => f[a] === b) && cs.every((c) => W.holds(c, f))) return true;
        }
        return false;
      };
    chk(
      !sat(q.clash) && q.clash.every((x) => sat(q.clash.filter((y) => y !== x))),
      `${JSON.stringify(text)} clash ${q.clash.join(' | ')}`,
    );
  }
  if (k === 2 && out.length)
    for (const c of C)
      if (!/y|[ab]/.test(c.s) && c.p.length && !/≠/.test(c.s)) inV(pick(out).ops.find((o) => o.name === 'f').t, c);
}
// the same for chosen conditions and all 256 functions on four elements
const X = { v: 'x' },
  O = { e: 0 },
  I1 = { e: 3 },
  F = (a) => ({ f: 'f', a }),
  N1 = (a) => ({ f: '¬', a }),
  q = (l, o, r) => ({ l, o, r }),
  QS = [
    [[q(F(X), '=', O)], q(X, '=', O)],
    [[q(F(X), '=', I1)], q(X, '=', I1)],
    [[q(F(X), '=', X)], q(X, '=', O)],
    [[q(F(X), '=', X)], q(O, '=', I1)],
    [[q(X, '≤', F(X))], q(X, '=', O)],
    [[q(F(X), '≤', X)], q(X, '=', I1)],
    [[q(F(F(X)), '=', O)], q(F(X), '=', O)],
    [[q(F(X), '=', N1(X))], q(O, '=', I1)],
    [[q(X, '≤', F(X))], q(F(X), '=', I1)],
    [[q(F(X), '=', O), q(F(N1(X)), '=', O)], q(O, '=', I1)],
    [[q(F(X), '=', F(N1(X)))], q(F(X), '=', O)],
    [[q(F(X), '=', F(O))], q(X, '=', O)],
  ];
const sy = (t) => t.v || ('e' in t ? (t.e ? '1' : '0') : t.f === 'f' ? `f(${sy(t.a)})` : `¬${sy(t.a)}`),
  hv = (t, f, x) => (t.v ? x : 'e' in t ? t.e : t.f === 'f' ? f[hv(t.a, f, x)] : 3 - hv(t.a, f, x)),
  hq = (l, f, x) => {
    const a = hv(l.l, f, x),
      b = hv(l.r, f, x);
    return l.o === '=' ? a === b : (a & ~b) === 0;
  };
for (const [p, c] of QS)
  for (let z = 0; z < 256; z++) {
    const f = [z & 3, (z >> 2) & 3, (z >> 4) & 3, z >> 6];
    if ([0, 1, 2, 3].every((x) => !p.every((l) => hq(l, f, x)) || hq(c, f, x)))
      inV(f, { p, c, s: `${p.map((l) => `${sy(l.l)} ${l.o} ${sy(l.r)}`).join(', ')} ⇒ ${sy(c.l)} ${c.o} ${sy(c.r)}` });
  }
console.log(n0 + ' checks, bad ' + bad + ', V(𝔄) answers', JSON.stringify(tally));
if (bad) process.exitCode = 1;
