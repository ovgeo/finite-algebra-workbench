// Congruence generation, Leibniz congruences, consequence, structural completeness, Latin squares.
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
const run = (t, k, p = {}) => E.run(t, typeof k === 'string' ? X[k] : k, p);
for (const k of [
  'Belnap bilattice FOUR',
  'MV-chain Ł₃',
  'Quandle of order 4',
  'Hilbert algebra, chain of 3',
  'Implication algebra',
  'Heyting chain of 3',
])
  console.log(k, '|', [...run('laws', k).lines, ...run('laws', k).terms].join(' | '));
// sentences
const S = [
  ['S₃', '∀x ∃y x·y=e', true],
  ['S₃', '∀x,y x·y=y·x', false],
  ['S₃', '∃x (x≠e and x·x=e)', true],
  ['Z₃', '∃x (x≠0 and x+x=0)', false],
  ['M₃', '∀x ∃y (x∧y=0 and x∨y=1)', true],
  ['Cube 2³', '∃u,v ∀x (x∧u=u and ∃y (x∧y=u and x∨y=v))', true],
  ['N₅', 'x≤z => x∨(y∧z)=(x∨y)∧z', false],
  ['M₃', 'x≤z ⇒ x∨(y∧z)=(x∨y)∧z', true],
  ['Z₄', 'x+x=0 => x=0', false],
  ['Z₃', 'x+x=0 => x=0', true],
  ['S₃', 'x·y=x·z ⇒ y=z', true],
  ['Brandt semigroup B₂', 'x·y=x·z, x≠x·x ⇒ y=z', false],
  ['Field F₄', '∀x (x=0 or ∃y x·y=y)', true],
  ['Heyting chain of 3', 'not (∀x (x∨(x→0)=x→x))', true],
  ['S₃', '∀x,y (x·y=y·x iff (inv(x)·y)·x=y)', true],
  ['Z₆', '∃a ∀x (x=0 or x=a or x=a+a or x=(a+a)+a or x=((a+a)+a)+a or x=(((a+a)+a)+a)+a)', true],
];
for (const [k, s, v] of S) {
  const r = run('sentence', k, { src: s });
  ok(r.v === v, k + ' ' + s + ' ' + r.v + ' ' + r.lines);
}
console.log(
  run('sentence', 'S₃', { src: 'x·y=y·x' }).lines.join(' '),
  '|',
  run('sentence', 'Cube 2³', { src: '∃x,y (x∧y=x and x≠y)' }).lines[0],
);
// Leibniz congruences against the definition; Θ and Sg against the engine
let nl = 0;
for (const [k, A] of Object.entries(X)) {
  if (A.n > 9) continue;
  const C = E.cons(A);
  for (let t = 0; t < 6; t++) {
    const D = [...Array(A.n).keys()].filter(() => Math.random() < 0.4);
    const fit = C.filter((p) => D.every((x) => [...Array(A.n).keys()].every((y) => p[x] !== p[y] || D.includes(y)))),
      nb = (p) => new Set(p).size,
      big = fit.reduce((a, b) => (nb(b) < nb(a) ? b : a));
    ok(E.leibniz(A, D).join() === big.join(), 'Leibniz ' + k + ' ' + D);
    nl++;
  }
  for (let t = 0; t < 3; t++) {
    const r = () => (Math.random() * A.n) | 0,
      a = r(),
      b = r(),
      c = r(),
      d = r();
    const g = run('gen', A, { pairs: [[a, b]], why: [c, d] });
    const p = E.cg(A, [[a, b]]);
    ok(g.v === (p[c] === p[d]), 'Θ ' + k);
    if (g.v && c !== d) ok(g.terms.length > 0, 'chain missing ' + k + [a, b, c, d]);
  }
}
console.log('Leibniz congruences', nl);
console.log(
  run('gen', 'Chain of 4', { pairs: [[1, 2]], why: [1, 2] }).lines.join(' '),
  run('gen', 'S₃', { pairs: [[0, 1]], why: [3, 5] }),
);
console.log(run('gen', 'S₃', { els: [1] }).lines.join(' '));
console.log(run('filters', 'S4, fork').lines.join('\n'));
for (const [k, D, s, v] of [
  ['Kleene algebra K₃', [2], 'p ⊨ p∨q', true],
  ['Kleene algebra K₃', [2], '⊨ p∨¬p', false],
  ['Kleene algebra K₃', [2], 'p∧¬p ⊨ q', true],
  ['Kleene algebra K₃', [1, 2], 'p∧¬p ⊨ q', false],
  ['Heyting chain of 3', [2], '¬p'.length ? '(p→0)→0 ⊨ p' : '', false],
  ['S4, chain of 2', [3], 'p ⊨ ¬◇¬p', true],
  ['S4, chain of 2', [3], '⊨ ◇◇p→◇p'.replace('→', '∧¬'), false],
  ['Łukasiewicz logic Ł₃', [2], 'p, p→q |= q', true],
]) {
  const r = run('conseq', k, { D, src: s });
  ok(r.v === v, k + ' ' + s + ' ' + r.v + r.lines);
}
for (const [k, v] of [
  ['Boolean algebra, 4 elements', true],
  ['Heyting chain of 3', true],
  ['MV-chain Ł₃', false],
  ['S5, cluster of 2', false],
  ['2-element lattice', true],
  ['2-element semilattice', true],
  ['Post algebra P₃', true],
  ['Kleene algebra K₃', false],
]) {
  const r = run('sc', k, { cap: 3000 });
  ok(r.v === v, 'structural completeness ' + k + ' ' + r.v);
  console.log('SC', k, r.v, v === r.v ? '' : '<> ' + v, r.lines[0].slice(0, 120));
}
for (const k of [
  'N₅',
  'M₃',
  'Divisors of 12',
  'Partitions of 4 points',
  'Fano plane',
  'Orthomodular lattice MO₂',
  'Cube 2³',
  'Free distributive lattice on 3',
]) {
  const r = run('latt', k);
  console.log(
    'LAT',
    k,
    r.lines[0],
    r.rows.map((x) => x.title + '=' + x.v).join(' '),
    '|',
    r.rows[0].lines[0],
    '|',
    r.rows[1].lines[0],
  );
}
const Z = (n) => ({
  name: 'Z' + n,
  n,
  ops: [{ name: '+', ar: 2, t: Array.from({ length: n * n }, (_, i) => (((i / n) | 0) + (i % n)) % n) }],
});
for (const n of [2, 3, 4, 5, 6, 7, 8]) {
  const r = run('latin', Z(n));
  console.log('LATIN Z' + n, r.lines.slice(1).join(' '));
}
console.log('V4', run('latin', 'Klein four-group').lines.slice(1).join(' '));
{
  const P = run('latin', 'Klein four-group').alg,
    s = new Set();
  for (let i = 0; i < 16; i++) s.add(P.ops[0].t[i] + ',' + P.ops[1].t[i]);
  ok(s.size === 16, 'orthogonal');
}
console.log(run('latin', 'M₃').lines[0]);
console.log(
  run('tmon', 'Cycle of 6', { cap: 5000 }).lines.join(' '),
  '|',
  run('tmon', '2-element lattice', { cap: 5000 }).lines.join(' '),
  '|',
  run('tmon', 'S₃', { cap: 5000 }).lines.join(' '),
);
console.log('problems', bad);
