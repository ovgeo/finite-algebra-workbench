// Formulas, tables and LaTeX in the form for new algebras.
const E = require('../engine.js')();
let n = 0,
  bad = 0;
const go = (k, s) => {
    try {
      return E.tableOps(k, s)
        .map((o) => o.name + '/' + o.ar + ' ' + o.t.join(''))
        .join(' | ');
    } catch (e) {
      return 'ERR ' + e.message;
    }
  },
  is = (k, s, w) => {
    n++;
    const g = go(k, s);
    if (w instanceof RegExp ? !w.test(g) : g !== w) {
      bad++;
      console.log('BAD', JSON.stringify(s), '→', g, 'expected', w);
    }
  };
const Z3 = '*/2 012120201';
is(3, '*/2: (x+y)%n\ng/1: x==0 ? 1 : 0', Z3 + ' | g/1 100');
is(3, 'x * y = (x + y) mod n', Z3);
is(3, 'x * y = x + y mod n', Z3);
is(3, 'x \\cdot y = (x + y) \\bmod n', '·/2 012120201');
is(3, '$x \\cdot y = x + y \\pmod{n}$', '·/2 012120201');
is(3, 'x \\ast y = x + y \\pmod 3', Z3);
is(3, '* = 0 1 2 | 1 2 0 | 2 0 1', Z3);
is(3, '* =\n0 1 2\n1 2 0\n2 0 1', Z3);
is(3, '*/2:\n0, 1, 2\n1, 2, 0\n2, 0, 1\ne = 0', Z3 + ' | e/0 0');
is(3, 'x \\vee y = \\max(x,y)\nx \\wedge y = \\min(x,y)\n\\neg x = n-1-x', '∨/2 012112222 | ∧/2 000011012 | ¬/1 210');
is(3, 'f(0) = 1', 'f/1 100');
is(3, 'f(x) = x\nf(0) = 1', 'f/1 112');
is(3, 'f(0)=1, 2', /Cannot read/);
is(3, 'x \\to y = \\begin{cases} 2 & x \\leq y \\\\ y & \\text{otherwise} \\end{cases}', '→/2 222022012');
is(3, 'f(x) = \\begin{cases}\n1 & \\text{if } x = 0,\\\\\n0 & \\text{otherwise.}\n\\end{cases}', 'f/1 100');
is(3, 'f(x) = \\begin{cases} 0 & x = 0 \\\\ 1 & x \\neq 0 \\end{cases}', 'f/1 011');
is(4, 'x^{-1} = -x mod n', 'inv/1 0321');
is(3, "x' = 2-x", '′/1 210');
is(5, 'f(x) = x^2 mod n', 'f/1 01441');
is(5, 'f(x) = 2x+1 mod n', 'f/1 13024');
is(3, 'd(x,y) = |x-y|', 'd/2 012101210');
is(3, 'd(x,y) = \\lvert x-y \\rvert', 'd/2 012101210');
is(3, 'x * y = xy mod n\n1 * 1 = 0', '*/2 000002021');
is(3, 'x * 0 = x\nx * y = 0', '*/2 000100200');
is(3, 'x * x = x\nx*y = 0', '*/2 000010002');
is(3, 'f(x) = x=0 or x=2 ? 1 : 0', 'f/1 101');
is(2, 'p(x,y,z) = x+y+z mod n', 'p/3 01101001');
is(3, 'm = 0 1 2', 'm/1 012');
is(3, '0 = 0\n1 = n-1', '0/0 0 | 1/0 2');
is(3, 'g/1', 'g/1 012');
is(3, '\\circ/2: x', '∘/2 000111222');
is(12, 'x * y = x*y mod 12\ne=1', /^\*\/2 .* \| e\/0 1$/);
is(3, 'f(x) = y', /not a variable/);
is(3, 'f(x) = x+1', /comes out as 3/);
is(3, 'f(5) = 1', /neither a variable/);
is(3, '* = 0 1 2 1', /has 4 values/);
is(3, 'f(0)=1\nf(0)=2', /two different/);
is(3, 'f(x)=x\nf(x,y)=x', /1 and with 2/);
is(3, 'hello', /Cannot read/);
is(3, 'f(x) = ', /missing/);
is(3, '* = 0 1 3 | 1 1 1 | 0 0 0', /3 in the table/);
is(3, 'f(x) = x/2', /Cannot read/);
is(3, '*/2: x\n*/2: y', /twice/);
is(3, 'f(x) = \\foo x', /Cannot read/);
const at = (a, s, w) => {
  n++;
  let g;
  try {
    const X = E.fromAtoms('t', a, s);
    g = X.ops
      .slice(5)
      .map((o) => o.name + ' ' + o.t.map((v) => X.labels[v]).join(' '))
      .join(' | ');
  } catch (e) {
    g = 'ERR ' + e.message;
  }
  if (w instanceof RegExp ? !w.test(g) : g !== w) {
    bad++;
    console.log('BAD', JSON.stringify(s), '→', g);
  }
};
at('ab', 'f(x) = \\begin{cases} 0 & x = 0 \\\\ 1 & \\text{otherwise} \\end{cases}', 'f 0 1 1 1');
at(
  'ab',
  '\\Diamond: a \\to b\nf(x) = \\begin{cases}\n b & \\text{if } x = a \\\\\n \\neg x & x \\neq a\n\\end{cases}\n\\Box(x) = \\neg \\Diamond \\neg x',
  '◇ 0 0 a a | f 1 b a 0 | □ b b 1 1',
);
at('ab', 'f(x) = \\begin{cases} 0 & x < a \\\\ 1 & \\text{otherwise} \\end{cases}', /write “x = an element”/);
console.log('checks', n, 'bad', bad);
