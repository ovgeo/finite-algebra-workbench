// The definitions: every fact, every verdict and every kind of operation that the page shows leads to one.
const E = require('../engine.js')(),
  G = require('../glossary.js');
E.setFinder(require('../eq.js')());
E.setCore(require('../core.js')());
let bad = 0,
  checks = 0;
const ok = (c, m) => {
  checks++;
  if (!c) {
    bad++;
    console.log('BAD', m);
  }
};
const keys = new Set(G.list.map((e) => e.key));
ok(keys.size === G.list.length, 'a key is used twice');
for (const e of G.list) {
  for (const f of ['title', 'def', 'ex', 'src']) ok(/\S/.test(e[f] || ''), `${e.key}: ${f} is empty`);
  for (const f of ['def', 'ex', 'src']) ok(/[.]$/.test(e[f]), `${e.key}: ${f} does not end with a full stop`);
  ok(!/[—–] |\betc\b|⁠/.test(e.def + e.ex), `${e.key}: wording`);
}
const has = (group, text, op) => (G.at(group, text) ? keys.has(G.at(group, text)) : G.find(text, op).length > 0);
// what may stand without a definition: counts and the operations themselves
const PLAIN = /^(Number|.* \(\d+\))$/;
const all = new Map(
  Object.values(E.EXL)
    .flat()
    .map((x) => [x[0], x[3]]),
);
for (const name of ['S4, fork', 'S₃', 'N₅', 'Z₃', 'Heyting chain of 3', 'Weak Kleene WK₃', 'Loop of order 5']) {
  const A = all.get(name)();
  for (const g of E.run('overview', A, {}).groups || [])
    if (g.h !== 'Operations')
      for (const [k] of g.rows) if (!PLAIN.test(k)) ok(has(g.h, k), `${g.h}: ${k} has no definition`);
  for (const t of ['vprofile', 'primality', 'latt', 'logic']) {
    const r = E.run(t, A, { cap: 5000, D: [A.n - 1], conn: '∇', k: 1, s: 1 });
    for (const x of r.rows || []) if (x.title) ok(has(r.title, x.title), `${r.title}: ${x.title} has no definition`);
  }
  const l = E.run('laws', A, {});
  for (const x of [...l.lines, ...(l.terms || [])])
    if (!/^No familiar/.test(x)) ok(G.find(x, true).length > 0, `kind of operation without a definition: ${x}`);
}
// words with more than one meaning lead to the right one
for (const [group, text, key] of [
  ['Lattice profile', 'Modular', 'mlat'],
  ['Congruences', 'Uniform', 'uniform'],
  ['Congruences', 'Lattice', 'conlat'],
])
  ok(G.at(group, text) === key, `${group}: ${text}`);
const first = (s, op) => (G.find(s, op)[0] || [])[2];
for (const [s, key, op] of [
  ['Congruence modular', 'cm'],
  ['Relatively complemented', 'relcompl'],
  ['Local deduction theorem', 'locded'],
  ['Weak Beth property', 'weakbeth'],
  ['·: abelian group; identity 0', 'abgroup', true],
  ['∨, ∧: non-modular lattice', 'mlat', true],
  ['·: Steiner quasigroup', 'steiner', true],
  ['the group of all sets', undefined],
])
  ok(first(s, op) === key, `${s}: ${first(s, op)} instead of ${key}`);
console.log(`definitions ${G.list.length}, checks ${checks}, bad ${bad}`);
process.exit(bad ? 1 : 0);
