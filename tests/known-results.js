// The published results listed on the page, each worked out again and compared with its source.
// The published results listed on the page, each worked out again and compared with its source.
const E = require('../engine.js')(),
  Q = require('../eq.js')(),
  K = require('../known.js')(E);
E.setFinder(Q);
if (E.setCore) E.setCore(require('../core.js')());
let bad = 0,
  n = 0;
for (const [g, l] of K)
  for (const x of l) {
    n++;
    const t = Date.now();
    let v;
    try {
      if (x.t === 'search') v = x.get(x.p.map((p) => E.run('search', null, p)));
      else {
        let A = x.A
          ? x.A()
          : Object.values(E.EXL)
              .flat()
              .find((y) => y[0] === x.a)[3]();
        if (x.o) A = { ...A, ops: x.o.map((s) => A.ops.find((o) => o.name === s)) };
        v = x.get(E.run(x.t, A, x.p));
      }
    } catch (e) {
      v = 'error: ' + e.message;
    }
    if (v !== x.want) {
      bad++;
      console.log('***', x.s, '|', v, '| expected', x.want);
    } else if (process.argv[2]) console.log('ok', Date.now() - t + 'ms', x.s.slice(0, 70), v);
  }
console.log('known results: checks', n, 'bad', bad);
process.exitCode = bad ? 1 : 0;
