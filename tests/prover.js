// Random problems: the prover, the counterexample finder and the rewriting certificate must never contradict each other, and damaged proofs must be rejected.
const Q = require('../eq.js')();
let seed = +process.argv[2] || 1;
const R = (n) => {
  seed = (seed * 1103515245 + 12345) & 0x7fffffff;
  return Math.floor((seed / 0x7fffffff) * n) % n;
};
const term = (d, vs, ops) => {
  if (d <= 0 || R(10) < 3) return vs[R(vs.length)];
  const o = ops[R(ops.length)];
  return o[1] === 2
    ? `(${term(d - 1, vs, ops)}${o[0]}${term(d - 1, vs, ops)})`
    : o[1] === 1
      ? `${o[0]}(${term(d - 1, vs, ops)})`
      : o[0];
};
let st = { proved: 0, model: 0, rules: 0, none: 0 },
  bad = 0,
  mut = 0,
  caught = 0;
const N = +process.argv[3] || 300;
for (let i = 0; i < N; i++) {
  const ops = [
      [['·', 2]],
      [
        ['·', 2],
        ['f', 1],
      ],
      [
        ['·', 2],
        ['a', 0],
      ],
      [
        ['·', 2],
        ['+', 2],
      ],
    ][R(4)],
    vs = ['x', 'y', 'z'].slice(0, 1 + R(3));
  const k = 1 + R(3),
    ax = [];
  for (let j = 0; j < k; j++) ax.push(term(1 + R(3), vs, ops) + ' = ' + term(R(3), vs, ops));
  const goal =
    (R(4) ? '' : term(1 + R(2), vs, ops) + ' = ' + term(R(2), vs, ops) + ' ⇒ ') +
    term(1 + R(3), vs, ops) +
    ' = ' +
    term(R(3), vs, ops);
  let p, f;
  const A = ax.join('\n');
  try {
    p = Q.QRUN.prove({ ax: A, goal, ms: 500 });
    f = Q.QRUN.find({ ax: A, goal, ms: 500, to: 5 });
  } catch (e) {
    if (/both a variable|used with/.test(e.message)) continue;
    bad++;
    console.log('ERROR', e.message, '\n', A, '\n', goal);
    continue;
  }
  if (p.v === true && f.v === false) {
    bad++;
    console.log('CONTRADICTION\n' + A + '\n' + goal);
  }
  if (p.v === true) st.proved++;
  else if (p.v === false) st.rules++;
  else if (f.v === false) st.model++;
  else st.none++;
  // damage a proof and see whether the checker notices
  if (p.v === true) {
    const pr = Q.parse(A, goal);
    const r = Q.prove(pr, { ms: 500, dd: 1, pw: 3, fg: 1 });
    if (r.status === 'proved') {
      const c = [...r.lemmas, ...r.goals].filter((m) => m.T.length > 2);
      if (c.length) {
        const m = c[R(c.length)],
          j = 1 + R(m.T.length - 2);
        const old = m.T[j];
        m.T[j] = { o: '·', a: [old, { v: 'q' }] };
        mut++;
        if (!Q.check(pr, r).ok) caught++;
      }
    }
  }
}
console.log(JSON.stringify(st), 'problems', bad, 'damaged proofs caught', caught, 'of', mut);
