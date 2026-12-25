// Meaning algebras, theories and Lindenbaum algebras against direct computation from the definitions, on random algebras and on the known logics.
// Meaning algebras, theories and Lindenbaum algebras against direct computation from the definitions, on random algebras and on the examples.
const E = require('../engine.js')();
let bad = 0,
  ok = 0;
const X = (n) =>
  Object.values(E.EXL)
    .flat()
    .find((x) => x[0] === n)[3]();
let seed = +(process.argv[2] || 5);
const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff,
  R = (n) => (rnd() * n) | 0;
const is = (what, a, b, ctx) => {
  if (JSON.stringify(a) === JSON.stringify(b)) ok++;
  else {
    bad++;
    if (bad < 15) console.log('BAD', what, a, b, ctx || '');
  }
};
const tup = (S, k) => (k ? tup(S, k - 1).flatMap((t) => S.map((x) => [...t, x])) : [[]]);
const app = (A, o, args) => {
  let i = 0;
  for (const a of args) i = i * A.n + a;
  return o.t[i];
};
// all functions on the given valuations that come from formulas, as strings of values; with one formula for each
function fns(A, V, k) {
  const m = new Map(),
    l = [];
  const add = (v, s) => {
    const q = v.join();
    if (!m.has(q)) {
      m.set(q, s);
      l.push(v);
    }
  };
  for (let j = 0; j < k; j++)
    add(
      V.map((v) => v[j]),
      'pqrstu'[j],
    );
  for (let n = -1; n !== l.length;) {
    n = l.length;
    if (n > 120) return null;
    for (const o of A.ops)
      for (const a of tup(E.range(n), o.ar)) {
        add(
          V.map((_, c) =>
            app(
              A,
              o,
              a.map((i) => l[i][c]),
            ),
          ),
          '',
        );
      }
  }
  return l;
}
const gen = (A, S) => {
  let s = new Set(S);
  for (let n = -1; n !== s.size;) {
    n = s.size;
    const l = [...s];
    for (const o of A.ops) for (const a of tup(l, o.ar)) s.add(app(A, o, a));
  }
  return [...s].sort((a, b) => a - b);
};
const ker = (F, cs) => {
  const f = new Map();
  return F.map((v, i) => {
    const q = cs.map((c) => v[c]).join();
    if (!f.has(q)) f.set(q, i);
    return f.get(q);
  });
};
function rterm(A, vs, d) {
  if (!d || rnd() < 0.25) return vs[R(vs.length)];
  const o = A.ops[R(A.ops.length)];
  if (!o.ar) return o.name;
  return `${o.name}(${E.range(o.ar)
    .map(() => rterm(A, vs, d - 1))
    .join(',')})`;
}
const bruteHoms = (B, A) =>
  tup(E.range(A.n), B.n).filter((h) =>
    B.ops.every((o, i) =>
      tup(E.range(B.n), o.ar).every(
        (a) =>
          h[app(B, o, a)] ===
          app(
            A,
            A.ops[i],
            a.map((x) => h[x]),
          ),
      ),
    ),
  );
function one(A, D, mode, cond, k, src, ctx) {
  let r;
  try {
    r = E.run('mean', A, { D, k, src, mode, cond, cap: 3000 });
  } catch (e) {
    if (/satisfies this condition/.test(e.message)) return;
    throw e;
  }
  const Vs = mode === 'cond' ? E.allowed(A, mode, cond) : E.range(A.n),
    at = 'pqrstu'.slice(0, k).split('');
  let all = tup(Vs, k);
  if (mode === 'gen') all = all.filter((v) => gen(A, v).length === A.n);
  if (!all.length) {
    is('none', r.v, null, ctx);
    return;
  }
  const G = src ? E.theory(A, src) : [],
    V = all.filter((v) => G.every((g) => D.includes(E.evalT(A, g.t, Object.fromEntries(at.map((p, i) => [p, v[i]]))))));
  if (!V.length) {
    is('inconsistent', /inconsistent/.test(r.lines.join()), true, ctx);
    return;
  }
  const F = fns(A, V, k);
  if (!F || r.v === null) return;
  const N = F.length,
    num = (s) => +s.replace(/,/g, ''),
    L = r.lines.join(' ');
  is('size', num(/F\/∼ has ([\d,]+)/.exec(L)[1]), N, ctx);
  is('alg', r.alg ? r.alg.n : N, N);
  const val = F.filter((v) => v.every((x) => D.includes(x))).length;
  is(
    'valid',
    /No formula is/.test(L)
      ? 0
      : /form one of the elements/.test(L)
        ? 1
        : num(/([\d,]+) of the elements consist/.exec(L)[1]),
    val,
    ctx,
  );
  is('models', r.mean.mt.rows.length < 40 ? r.mean.mt.rows.reduce((s, x) => s + x.c, 0) : V.length, V.length, ctx);
  // theories: the sets of formulas true in all models of some set
  if (V.length <= 12) {
    const T = new Map();
    for (let K = 0; K < 1 << V.length; K++) {
      const cs = E.range(V.length).filter((i) => (K >> i) & 1),
        t = F.map((v) => (cs.every((c) => D.includes(v[c])) ? 1 : 0)).join('');
      if (!T.has(t)) T.set(t, cs);
    }
    is('theories', r.mean.th.n, T.size, ctx);
    const single = new Set(V.map((_, c) => F.map((v) => (D.includes(v[c]) ? 1 : 0)).join('')));
    is('single', r.mean.th.items ? r.mean.th.items.filter((x) => x.one).length : single.size, single.size, ctx);
    if (r.mean.th.items) {
      const mine = r.mean.th.items.map((x) => [x.t, x.size, x.mods].join('/')).sort(),
        theirs = [...T.keys()]
          .map((t) => {
            const M = E.range(V.length).filter((c) => F.every((v, i) => t[i] === '0' || D.includes(v[c])));
            return [[...t].filter((x) => x === '1').length, new Set(ker(F, M)).size, M.length].join('/');
          })
          .sort();
      is('theory data', mine, theirs, ctx);
      for (const x of r.mean.th.items) {
        const M = V.filter((v) =>
          x.ax.every((s) =>
            D.includes(E.evalT(A, E.theory(A, s)[0].t, Object.fromEntries(at.map((p, i) => [p, v[i]])))),
          ),
        );
        is('axioms', M.length, x.mods, ctx);
      }
    }
    const cr = r.rows.find((x) => /^Every congruence/.test(x.title));
    if (cr && N <= 8) {
      let c = 0;
      const all1 = new Set();
      const parts = (p, m) => {
        if (p.length === N) {
          all1.add(p.slice());
          return;
        }
        for (let j = 0; j <= m; j++) parts([...p, j], Math.max(m, j + 1));
      };
      parts([], 0);
      for (const p of all1)
        if (
          A.ops.every((o) =>
            tup(E.range(N), o.ar).every((a) =>
              a.every((_, j) =>
                E.range(N).every((y) => {
                  if (p[y] !== p[a[j]]) return true;
                  const b = a.slice();
                  b[j] = y;
                  const f = (z) =>
                    F.findIndex((v) =>
                      v.every(
                        (q, c) =>
                          q ===
                          app(
                            A,
                            o,
                            z.map((i) => F[i][c]),
                          ),
                      ),
                    );
                  return p[f(a)] === p[f(b)];
                }),
              ),
            ),
          )
        )
          c++;
      const rel = new Set();
      for (let K = 0; K < 1 << V.length; K++)
        rel.add(
          ker(
            F,
            E.range(V.length).filter((i) => (K >> i) & 1),
          ).join(),
        );
      is('congruences', num(/has ([\d,]+) congr/.exec(cr.lines[0])[1]), c, ctx);
      const g = /(\d+) of them (?:is|are)/.exec(cr.lines[0]);
      is('relative', g ? +g[1] : c, rel.size, ctx);
      const f = r.rows[0].v;
      if (f) is('filter: theories = relative congruences', T.size, rel.size, ctx);
    }
  }
  // filter property, by its definition on the values that formulas take
  const top = mode === 'cond' ? gen(A, Vs) : E.range(A.n),
    B2 = fns(A, tup(top, 2), 2),
    U = fns(
      A,
      top.map((x) => [x]),
      1,
    );
  if (B2 && U) {
    const P = tup(top, 2),
      del = B2.filter((t) => P.every(([a, b], i) => a !== b || D.includes(t[i]))),
      f1 = del.length > 0 && P.every(([a, b], i) => a === b || del.some((t) => !D.includes(t[i]))),
      f2 = top.every(
        (a, i) =>
          D.includes(a) ||
          U.some((s) => U.some((t) => s[i] !== t[i] && top.every((b, j) => !D.includes(b) || s[j] === t[j]))),
      );
    is('filter property', r.rows[0].v, f1 && f2, ctx);
  }
  const get = (t) => {
      const x = r.rows.find((x) => x.title === t);
      return x ? x.v : undefined;
    },
    sem = get('Semantical substitution property'),
    con = get('Conditional semantical substitution property'),
    syn = get('Syntactical substitution property');
  if (mode !== 'all') {
    const K = mode === 'gen' ? k : Math.max(Vs.length, top.length);
    if (K <= 3 && A.n ** K <= 64) {
      const W = tup(E.range(A.n), K),
        M = mode === 'gen' ? W.filter((v) => gen(A, v).length === A.n) : tup(Vs, K),
        inM = new Set(M.map((v) => v.join())),
        U = tup(top, K),
        FF = fns(A, U, K);
      if (FF) {
        const at = U.map((v) => inM.has(v.join())),
          mi = E.range(U.length).filter((i) => at[i]),
          oi = E.range(U.length).filter(
            (i) =>
              !at[i] &&
              M.some((v) => {
                const g = gen(A, v);
                return U[i].every((x) => g.includes(x));
              }),
          );
        is('semantical', sem, !oi.length, ctx);
        const key = FF.map((v) => mi.map((c) => v[c]).join());
        const f = new Map();
        const holds = (c) => {
          f.clear();
          return FF.every((v, i) => {
            if (!f.has(key[i])) f.set(key[i], v[c]);
            return f.get(key[i]) === v[c];
          });
        };
        if (oi.length && con !== undefined && con !== null) is('conditional', con, !oi.some(holds), ctx);
        const valid = FF.filter((v) => mi.every((c) => D.includes(v[c])));
        if (oi.length && syn !== undefined && syn !== null)
          is(
            'syntactical',
            syn,
            oi.every((c) => valid.every((v) => D.includes(v[c]))),
            ctx,
          );
      }
    }
    if (mode === 'cond' && A.n <= 4) {
      const Ss = [
        ...new Set(
          E.range(1 << A.n)
            .filter((m) => m)
            .map((m) =>
              gen(
                A,
                E.range(A.n).filter((i) => (m >> i) & 1),
              ).join(),
            ),
        ),
      ]
        .map((s) => s.split(',').map(Number))
        .filter((s) => s.every((x) => top.includes(x)));
      const inA = (s) => {
        const C = E.subAlg(A, s),
          H = bruteHoms(C, A);
        return E.range(1 << C.n).some((m) => {
          const g = E.range(C.n).filter((i) => (m >> i) & 1);
          if (gen(C, g).length !== C.n) return false;
          const h = H.filter((h) => g.every((x) => Vs.includes(h[x])));
          return E.range(C.n).every((a) => E.range(a).every((b) => h.some((q) => q[a] !== q[b])));
        });
      };
      const v = get('Alg⊨ is closed under subalgebras');
      if (sem === false) is('subalgebras', v, Ss.every(inA) ? null : false, ctx);
    }
  }
}
// the known logics on the page, with one atom
for (const [, l] of E.LOGICS)
  for (const [name, ex, d, , o = {}] of l) {
    const A = X(ex),
      L = A.labels || E.range(A.n).map(String),
      D = d.map((s) => L.indexOf(s));
    is('designated', D.includes(-1), false, name);
    if (A.n <= 5)
      for (const src of ['', 'p', 'p → p'].filter((s) => !/→/.test(s) || A.ops.some((o) => o.name === '→')))
        one(A, D, o.cond ? 'cond' : 'all', o.cond || '', 1, src, name);
  }
const names = E.range(12).map((i) => 'fghjkl'[i % 6]);
for (let i = 0; i < +(process.argv[3] || 150); i++) {
  const n = 2 + R(2),
    A = {
      name: 'R',
      n,
      ops: E.range(1 + R(3)).map((j) => {
        const ar = j === 0 ? 1 + R(2) : R(3);
        return { name: names[j], ar, t: E.range(n ** ar).map(() => R(n)) };
      }),
    },
    D = E.range(n).filter(() => rnd() < 0.5);
  if (!D.length || D.length === n) D.splice(0, D.length, R(n));
  const k = 1 + R(2),
    at = ['p', 'q'].slice(0, k),
    src =
      rnd() < 0.6
        ? E.range(1 + R(2))
            .map(() => rterm(A, at, 2))
            .join(', ')
        : '',
    m = rnd(),
    mode = m < 0.4 ? 'all' : m < 0.75 ? 'cond' : 'gen',
    cond =
      mode === 'cond'
        ? rnd() < 0.5
          ? `${rterm(A, ['x'], 2)} = ${rterm(A, ['x'], 2)}`
          : `x ∈ {${
              E.range(n)
                .filter(() => rnd() < 0.6)
                .join(', ') || 0
            }}`
        : '',
    ctx = JSON.stringify([A.ops, D, k, src, mode, cond]);
  try {
    one(A, D, mode, cond, k, src, ctx);
  } catch (e) {
    bad++;
    console.log('ERR', e.message, ctx, e.stack.split('\n')[1]);
  }
  // the way back
  try {
    const Ss = E.subs(A).filter((s) => s.length);
    let B = E.subAlg(A, Ss[R(Ss.length)]);
    if (rnd() < 0.5 && B.n <= 3) B = E.product([B, E.subAlg(A, Ss[R(Ss.length)])]);
    if (rnd() < 0.4) {
      const c = E.cons(B);
      B = E.quot(B, c[R(c.length)]);
    }
    if (B.n > 9) continue;
    const r = E.run('theoryOf', A, { D, B, cap: 3000 }),
      H = A.n ** B.n <= 6000 ? bruteHoms(B, A) : null;
    if (!H) continue;
    const sep = E.range(B.n).every((a) => E.range(a).every((b) => H.some((h) => h[a] !== h[b])));
    if (B.n > 1 && !/No set of formulas|too many|not be expressed/.test(r.lines.join(' ')))
      is('in Alg⊨', r.v, sep, ctx);
    if (r.back && B.n > 1) {
      const kk = r.back.k,
        at = 'pqrstu'.slice(0, kk).split(''),
        G = r.back.src ? E.theory(A, r.back.src) : [],
        V = tup(E.range(A.n), kk).filter((v) =>
          G.every((g) => D.includes(E.evalT(A, g.t, Object.fromEntries(at.map((p, i) => [p, v[i]]))))),
        );
      const m = E.run('mean', A, { D, k: Math.max(kk, 1), src: r.back.src, mode: 'all', cap: 3000 });
      if (kk) {
        is('same size', m.alg ? m.alg.n : 0, B.n, ctx);
        if (m.alg && m.alg.n === B.n) is('isomorphic', E.iso(m.alg, B), true, ctx);
      } else is('constants', E.sg(A, []).length > 0, true);
    }
  } catch (e) {
    bad++;
    console.log('ERR back', e.message, ctx, e.stack.split('\n')[1]);
  }
  try {
    const f = () => rterm(A, ['p', 'q'], 2),
      s = `${f()}, ${f()} ⊨ ${f()}`,
      t = E.run('transl', A, { D, src: s }),
      c = E.run('conseq', A, { D, src: s });
    if (t.v !== null) is('translation', t.v, c.v, ctx + s);
    is('agree', /disagree/.test(t.lines.join()), false, ctx + s);
    const e1 = `${f()} = ${f()} => ${f()} = ${f()}`,
      u = E.run('transl', A, { D, src: e1 });
    is('agree 2', /disagree/.test(u.lines.join()), false, ctx + e1);
    if (u.v !== null) is('sentence', u.v, E.run('sentence', A, { src: e1 }).v, ctx + e1);
  } catch (e) {
    bad++;
    console.log('ERR tr', e.message, ctx, e.stack.split('\n')[1]);
  }
}
console.log('meaning algebras and theories: checks', ok, 'bad', bad);
process.exitCode = bad ? 1 : 0;
