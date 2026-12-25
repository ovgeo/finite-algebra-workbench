// Every link opens what it was made from, and damaged links are refused.
const E = require('../engine.js')(),
  Q = require('../eq.js')(),
  L = require('../link.js');
const LQ = [
  ['vprofile', 'Profile of V(𝔄)'],
  ['subvar', 'Lattice of subvarieties'],
  ['si', 'Subdirectly irreducibles'],
  ['vcep', 'Congruence extension and amalgamation'],
  ['supap', 'Superamalgamation'],
  ['types', 'Omitted types'],
  ['spec', 'Free spectrum'],
  ['free', 'Free algebra on k generators'],
  ['cd', 'Distributive'],
  ['cm', 'Modular'],
  ['perm', 'n-permutable'],
  ['sd', 'Semidistributive'],
  ['sdmeet', 'Meet-semidistributive'],
  ['maltsev', 'Maltsev'],
  ['majority', 'Majority'],
  ['minority', 'Minority'],
  ['pixley', 'Pixley'],
  ['semilattice', 'Semilattice'],
  ['diff', 'Difference'],
  ['taylor', 'Taylor'],
  ['weak3', 'Weak 3-edge'],
  ['nu', 'Near-unanimity'],
  ['wnu', 'Weak near-unanimity'],
  ['qwnu', 'Quasi weak near-unanimity'],
  ['edge', 'k-edge'],
  ['cyclic', 'Cyclic'],
  ['decomp', 'Decompositions'],
  ['primality', 'Primality and relatives'],
  ['center', 'Center'],
  ['bases', 'Generating sets'],
  ['finv', 'Fully invariant congruences'],
  ['qcrit', 'Quasicritical'],
  ['qcong', 'Quasicritical congruences'],
  ['upoly', 'Unary polymorphisms'],
  ['laws', 'What kind of algebra is it?'],
  ['slaws', 'Short laws'],
  ['latt', 'Lattice profile'],
  ['filters', 'Filters and ideals'],
  ['dual', 'Dual structure'],
  ['latin', 'Latin squares'],
  ['tmon', 'Translation monoid'],
  ['axioms', 'Cylindric and relation algebra axioms'],
  ['inV', '𝔅 in V(𝔄)'],
  ['inQ', '𝔅 in SP(𝔄)'],
  ['subdir', 'Subdirect products of 𝔄 and 𝔅'],
  ['homs', 'Homomorphisms 𝔄 → 𝔅'],
  ['clone', 'Operations of 𝔅 as terms of 𝔄'],
];
const K = L(
  E,
  LQ.map((q) => [q[0], q[1]]),
  Q.THEORY,
);
(async () => {
  let n = 0,
    bad = 0,
    len = [];
  const names = new Set();
  const ok = (c, m) => {
    n++;
    if (!c) {
      bad++;
      if (bad < 12) console.log('BAD', m);
    }
  };
  const pure = (A) => ({
    name: A.name,
    n: A.n,
    ...(A.labels ? { labels: A.labels } : {}),
    ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: Array.from(o.t) })),
  });
  const S = [];
  for (const l of Object.values(E.EXL)) for (const [k, , , f] of l) S.push(pure({ ...f(), name: k }));
  for (const A of S) {
    const h = await K.pack({ A });
    ok(/^[a-z0-9-]+$/.test(h) && !names.has(h), 'name ' + A.name + ' ' + h);
    names.add(h);
    const r = await K.unpack(h);
    ok(r && K.body(r.A) === K.body(A) && !r.i, 'example ' + A.name);
    for (const [id] of LQ) {
      const h = await K.pack({ A, t: 'x', i: id, std: true });
      ok(!names.has(h), 'clash ' + h);
      names.add(h);
      const r = await K.unpack(h);
      ok(r && r.i === id && K.body(r.A) === K.body(A), 'question ' + h);
    }
    // changed algebra: spelled out in full
    if (A.ops.reduce((s, o) => s + o.t.length, 0) <= 6000) {
      const B = pure(A);
      const o = B.ops[0];
      o.t[0] = (o.t[0] + 1) % B.n;
      B.name = A.name + ' é "edited"';
      const q = {
        A: B,
        t: 'term',
        T: 'Maltsev term',
        p: { cap: 20000, k: 3, id: 'maltsev', B: S[3], C: B, why: [1, 2] },
        i: 'maltsev',
      };
      const h = await K.pack(q),
        r = await K.unpack(h);
      len.push([h.length, A.name]);
      ok(/^w-[a-z0-9]+$/.test(h), 'alphabet');
      ok(r && JSON.stringify(r) === JSON.stringify(q), 'roundtrip ' + A.name);
    }
  }
  for (const k in Q.THEORY) {
    const h = await K.pack({ ax: Q.THEORY[k][0], goal: Q.THEORY[k][1], ms: 30000, th: k }),
      r = await K.unpack(h);
    ok(h.startsWith('theory-') && r.goal === Q.THEORY[k][1], 'theory ' + k);
    const g = await K.pack({ ax: Q.THEORY[k][0], rel: 'a = a\nb = b', ms: 10000, th: k }),
      s = await K.unpack(g);
    ok(s.rel === 'a = a\nb = b' && s.ax === Q.THEORY[k][0], 'relations ' + k);
  }
  // damaged and hostile links
  let caught = 0,
    same = 0;
  const h0 = await K.pack({ A: { ...S[5], name: 'q' }, t: 'types', p: { cap: 20000 } });
  const Rn = (m) => (Math.random() * m) | 0;
  for (let i = 0; i < 3000; i++) {
    let h = h0;
    const c = [...h];
    for (let j = 0; j < 1 + Rn(3); j++) c[3 + Rn(c.length - 3)] = '0123456789abcdefghijklmnopqrstuvwxyz'[Rn(36)];
    h = c.join('').slice(0, Rn(4) ? undefined : Rn(c.length));
    if (h === h0) {
      same++;
      continue;
    }
    let r;
    try {
      r = await K.unpack(h);
    } catch {
      caught++;
      continue;
    }
    if (!r) caught++;
    else if (E.check(r.A)) {
      bad++;
      console.log('accepted a broken algebra');
    }
  }
  for (const h of [
    '',
    'boolean',
    'settings',
    'w-',
    'w-z',
    'w-zzzzz',
    'theory-',
    'theory-x',
    'constructor',
    '--proto--',
  ])
    try {
      const r = await K.unpack(h);
      ok(!r, 'accepted ' + h);
    } catch {}
  len.sort((a, b) => a[0] - b[0]);
  console.log('checks', n, 'bad', bad, 'names', names.size, 'damaged rejected', caught, 'of', 3000 - same);
  console.log(
    'length of full links: median',
    len[len.length >> 1][0],
    'longest',
    len
      .slice(-4)
      .map((x) => x.join(' '))
      .join('; '),
  );
})();
