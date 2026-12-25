// Universal properties of coproducts and pushouts, subdirect products, duals, neat reducts, ordinal sums.
const E = require('../engine.js')();
const X = {};
for (const l of Object.values(E.EXL)) for (const [k, , , f] of l) X[k] = { ...f(), name: k };
let bad = 0;
const ok = (c, m) => {
  if (!c) {
    bad++;
    console.log('PROBLEM', m);
  }
};
// coproducts: every pair of maps must factor uniquely, tested against several targets
let u = 0;
const fam = [
  ['2-element lattice', 'Chain of 4', 'N₅', 'M₃'],
  ['Heyting chain of 3', 'Heyting chain of 4', 'Heyting algebra 2² ⊕ 1'],
  ['Boolean algebra, 4 elements'],
  ['S4, chain of 2', 'S5, cluster of 2', 'K, one arrow'],
  ['Kleene algebra K₃', 'De Morgan algebra, 4 elements'],
  ['Weak Kleene WK₃'],
  ['2-element semilattice'],
  ['Implication algebra'],
  ['MV-chain Ł₃'],
];
for (const l of fam)
  for (const g of l) {
    const A = X[g],
      V = E.run('path', A, { id: 'cd', cap: 20000 }).v === true,
      K = V ? E.run('si', A, { cap: 20000 }).algs || [] : [A];
    const T = [A, ...K].filter((D) => D.n <= 9);
    const small = [A, ...K].filter((D) => D.n <= 5);
    for (const B of small)
      for (const C of small) {
        let r;
        try {
          r = E.coproduct(V ? K : [A], B, C, null, null, 3000);
        } catch (e) {
          if (e.message !== 'cap') throw e;
          continue;
        }
        if (r.triv || r.n > 400) continue;
        const P = { ...r, A: null };
        const alg = E.run('coprod', A, { B, C, cap: 3000 });
        if (!alg.alg) continue;
        const Q = alg.alg;
        ok(E.check(Q) === null || !E.check(Q), 'check ' + g);
        const gen = new Set([...r.i, ...r.j]);
        for (const D of T) {
          const hb = E.homs(B, D),
            hc = E.homs(C, D),
            hp = E.homs(Q, D);
          u++;
          ok(
            hp.length === hb.length * hc.length,
            `coproduct ${g} ${B.n} ${C.n} into ${D.n}: ${hp.length} vs ${hb.length}*${hc.length}`,
          );
          const seen = new Set(hp.map((h) => r.i.map((e) => h[e]).join() + '|' + r.j.map((e) => h[e]).join()));
          ok(seen.size === hp.length, 'not unique');
        }
        if (B.n * C.n <= 16 && B === C) {
          // pushouts over a random subalgebra
          const S = E.subs(B).filter((s) => s.length);
          const s = S[(Math.random() * S.length) | 0],
            R = E.subAlg(B, s),
            qs = E.homs(R, C, { inj: true });
          const q = qs[(Math.random() * qs.length) | 0];
          const p = E.run('coprod', A, { B, C, S: s, q, cap: 3000 });
          if (p.alg) {
            const am = E.run('amalg', A, { B, C, S: s, q, cap: 20000 });
            if (am.v !== null && V)
              ok(am.v === p.v && (!am.v || am.v2 === p.v2), `pushout vs amalgam ${g} ${am.v} ${p.v} ${am.v2} ${p.v2}`);
            for (const D of T.slice(0, 3)) {
              let c = 0;
              for (const x of E.homs(B, D)) for (const y of E.homs(C, D)) if (s.every((b, k) => x[b] === y[q[k]])) c++;
              u++;
              ok(E.homs(p.alg, D).length === c, 'pushout count ' + g);
            }
          }
        }
      }
  }
console.log('universal property tests', u);
const L1 = { name: '1', n: 1, ops: X['2-element lattice'].ops.map((o) => ({ name: o.name, ar: o.ar, t: [0] })) };
ok(E.run('coprod', X['2-element lattice'], { B: L1, C: L1, cap: 999 }).size === 4, 'F(2) of distributive lattices');
ok(
  E.run('coprod', X['Boolean algebra, 4 elements'], {
    B: X['Boolean algebra, 4 elements'],
    C: X['Boolean algebra, 4 elements'],
    cap: 999,
  }).size === 16,
  'BA 4+4',
);
// subdirect products by the definition
let sd = 0;
for (const [a, b] of [
  ['2-element lattice', 'Chain of 4'],
  ['Heyting chain of 3', 'Heyting chain of 3'],
  ['Z₄', 'Z₄'],
  ['Z₃', 'Z₃'],
  ['Klein four-group', 'Klein four-group'],
  ['2-element semilattice', '2-element semilattice'],
  ['S5, cluster of 2', 'S5, cluster of 2'],
  ['Rock, paper, scissors', 'Rock, paper, scissors'],
  ['S₃', 'S₃'],
]) {
  const A = X[a],
    B = X[b],
    r = E.run('subdir', A, { B, cap: 9999 });
  const P = E.product([A, B]);
  let c = 0,
    f = 0;
  for (const s of E.subs(P, 9999)) {
    const R = s.map((x) => [(x / B.n) | 0, x % B.n]);
    if (new Set(R.map((x) => x[0])).size < A.n || new Set(R.map((x) => x[1])).size < B.n) continue;
    c++;
    const H = new Set(R.map((x) => x.join()));
    if (R.every(([p, q]) => R.every(([p2, q2]) => q2 !== q || R.every(([p3, q3]) => p3 !== p2 || H.has(p + ',' + q3)))))
      f++;
  }
  sd++;
  const m = /are (\d+) subdirect/.exec(r.lines[0]) || [0, 1];
  ok(+m[1] === c, 'subdirect count ' + a + ' ' + m[1] + ' ' + c);
  const all = /^Every/.test(r.lines[1]);
  ok(
    all === (f === c) && (all || +/^(\d+)/.exec(r.lines[1])[1] === f),
    'fibre count ' + a + ' ' + r.lines[1].slice(0, 30) + ' ' + f,
  );
  console.log('  subdirect', a, '×', b, c, 'fibre', f);
}
// complex algebra, relativization, neat reducts, ordinal sums, duals
const cz = E.complexAlg(X['Z₃']);
ok(
  cz.ops.find((o) => o.name === '+').t.join() === X['Subsets of Z₃'].ops.find((o) => o.name === ';').t.join(),
  'Cm Z3',
);
const nr = E.neatReduct(X['Minimal CA₃'], 2);
ok(nr.n === 4 && E.iso(nr, X['Minimal CA₂']), 'Nr2 of CA3 ' + nr.n);
ok(E.neatReduct(X['Minimal CA₃'], 1).n === 2, 'Nr1');
for (const m of [2, 4]) {
  const F = E.setAlg({ n: 3, m, kind: 'cyl', rels: '' }).A;
  const N = E.neatReduct(F, 2);
  ok(E.run('axioms', N, {}).v === true, 'Nr2 axioms');
}
const Rl = E.relativize(X['Cylindric set algebra, n = 2'], 7);
ok(Rl.n === 8, 'Rl size');
console.log(
  '  Rl satisfies CA₂:',
  E.run('axioms', Rl, {})
    .rows.filter((r) => r.v === false)
    .map((r) => r.title)
    .join('; ') || 'yes',
);
const h5 = E.ordinalSum(
  X['Boolean algebra, 4 elements'],
  { ...X['2-element lattice'], n: 1, ops: X['2-element lattice'].ops.map((o) => ({ ...o, t: [0] })) },
  false,
);
console.log('  ordinal sum 2²⊕1', h5.A.n, 'dropped', h5.drop.join());
const s1 = E.ordinalSum(X['Heyting chain of 3'], X['Heyting algebra 2² ⊕ 1'], true),
  H = s1.A;
ok(
  H.n === 7 && ['x∧(x→y)=x∧y', 'y∧(x→y)=y', 'x→(y∧z)=(x→y)∧(x→z)', '0∧x=0'].every((e) => E.holds(H, e).ok),
  'Heyting sum',
);
ok(
  E.iso(
    E.ordinalSum(X['Heyting chain of 3'], X['Heyting chain of 3'], false).A,
    E.ordinalSum(X['Heyting chain of 4'], X['Heyting chain of 3'], true).A,
  ),
  'chains',
);
let du = 0;
for (const [k, A] of Object.entries(X)) {
  const r = E.run('dual', A, {});
  if (r.atoms) {
    const B = E.fromAtoms('t', ...r.atoms);
    const strip = (C) => ({ ...C, ops: C.ops.slice().sort((a, b) => (a.name < b.name ? -1 : 1)) });
    du++;
    ok(E.iso(strip(A), strip(B)), 'dual of ' + k);
  } else if (/Poset/.test(r.title)) {
    du++;
    const ji = r.lines[0].split(': ')[1].split('. The')[0].split(', '),
      rel = (r.terms[0] || '').startsWith('No') ? [] : r.terms.map((t) => t.split(' < '));
    const le = ji.map((a) => ji.map((b) => a === b));
    for (const [a, b] of rel) le[ji.indexOf(a)][ji.indexOf(b)] = true;
    for (let k = 0; k < ji.length; k++)
      for (let i = 0; i < ji.length; i++) for (let j = 0; j < ji.length; j++) if (le[i][k] && le[k][j]) le[i][j] = true;
    let c = 0;
    for (let m = 0; m < 1 << ji.length; m++) {
      let d = true;
      for (let i = 0; i < ji.length && d; i++)
        for (let j = 0; j < ji.length; j++)
          if (le[i][j] && (m >> j) & 1 && !((m >> i) & 1)) {
            d = false;
            break;
          }
      if (d) c++;
    }
    ok(c === A.n, 'down-sets ' + k + ' ' + c + ' ' + A.n);
  }
}
console.log('duals', du);
const t = E.addTerm(X['Heyting chain of 3'], '¬(x) = x→0');
ok(t.t.join() === '2,0,0', 'addTerm');
const th = E.run('con', X['S₃'], {}).parts;
ok(
  th.every((p) => {
    const c = E.congAlg(X['S₃'], p);
    return !E.check(c) && c.n >= 6;
  }),
  'congruence algebra',
);
console.log('problems', bad);
