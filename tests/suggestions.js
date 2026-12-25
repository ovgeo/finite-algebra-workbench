// The formulas that the page suggests can be read and answered in every example, and abbreviations such as → and 1 mean what they should.
// The formulas that the page suggests can be read and answered in every example and every known logic, and abbreviations mean what they should.
const E = require('../engine.js')();
let bad = 0,
  n = 0;
const no = (...x) => {
  bad++;
  if (bad < 25) console.log('BAD', ...x);
};
const ex = (n) => ({
  ...Object.values(E.EXL)
    .flat()
    .find((x) => x[0] === n)[3](),
  name: n,
});
const all = [
  ...Object.values(E.EXL)
    .flat()
    .map((x) => [x[0], ex(x[0]), null]),
  ...E.LOGICS.flatMap((g) => g[1]).map(([name, k, d]) => {
    const A = ex(k);
    return [name, A, d.map((s) => (A.labels || E.range(A.n).map(String)).indexOf(s))];
  }),
];
for (const [name, A, D0] of all) {
  const h = E.hints(A),
    D = D0 || [A.n - 1],
    t = (what, f) => {
      n++;
      try {
        f();
      } catch (e) {
        if (!(e instanceof E.Cap) && e.message !== 'cap') no(name, what, JSON.stringify(h[what]), e.message);
      }
    };
  if (process.argv[2] && D0) console.log(name, '|', Object.values(h).join(' | '));
  t('eq', () => E.run('eq', A, { src: h.eq }));
  if (A.n > 16) continue;
  t('cons', () => E.run('conseq', A, { D, src: h.cons }));
  t('quasi', () => E.run('transl', A, { D, src: h.quasi, cap: 400 }));
  t('cons', () => E.run('transl', A, { D, src: h.cons, cap: 400 }));
  t('theory', () => E.theory(A, h.theory));
  t('des', () => E.solutions(A, h.des));
  for (const c of h.cond.split(', or ')) t('cond', () => E.allowed(A, 'cond', c));
}
// 1 stands for the top element, or is refused when it could mean something else
for (const [k, want] of [
  ['Heyting algebra 2² ⊕ 1', 4],
  ['MV-chain Ł₃', 2],
  ['MV-chain Ł₄', 3],
  ['Heyting chain of 3', null],
  ['Heyting chain of 4', null],
  ['Łukasiewicz logic Ł₃', null],
  ['Sugihara chain S₃', null],
  ['Boolean algebra, 4 elements', 3],
]) {
  n++;
  const A = ex(k);
  let got = null;
  try {
    got = E.evalT(A, E.parseTerm(A, '1').t, {});
  } catch (e) {
    if (!/no constant 1/.test(e.message)) no(k, e.message);
  }
  if (got !== want) no('1 in', k, got, want);
}
{
  n++;
  const A = ex('MV-chain Ł₃');
  for (let x = 0; x < 3; x++)
    for (let y = 0; y < 3; y++)
      if (E.evalT(A, E.parseTerm(A, 'x -> y').t, { x, y }) !== Math.min(2, 2 - x + y)) no('→ in Ł₃', x, y);
}
{
  n++;
  const A = ex('Boolean algebra, 4 elements');
  for (let x = 0; x < 4; x++)
    for (let y = 0; y < 4; y++) if (E.evalT(A, E.parseTerm(A, 'x <-> y').t, { x, y }) !== (3 ^ x ^ y)) no('↔', x, y);
}
console.log('suggestions and abbreviations: checks', n, 'bad', bad);
process.exitCode = bad ? 1 : 0;
