// LaTeX and keyboard input, for equations, sentences and axioms.
const E = require('../engine.js')(),
  Q = require('../eq.js')();
const f = {};
for (const l of Object.values(E.EXL)) for (const [k, , , g] of l) f[k] = g();
let n = 0,
  bad = 0;
const show = (t) => (t.v !== undefined ? t.v : `${t.o.name}(${t.a.map(show).join()})`);
const pe = (A, s) => {
  const r = E.parseEq(A, s);
  return show(r.l) + ' = ' + show(r.r);
};
const same = (k, a, b) => {
  n++;
  let x, y;
  try {
    x = pe(f[k], a);
  } catch (e) {
    x = 'ERR ' + e.message;
  }
  try {
    y = pe(f[k], b);
  } catch (e) {
    y = 'ERR ' + e.message;
  }
  if (x !== y || x.startsWith('ERR')) {
    bad++;
    console.log('BAD', k, a, '→', x, '|', y);
  }
};
const L = 'S4, fork';
same(L, 'x \\wedge y = y \\wedge x', 'x∧y = y∧x');
same(L, '$x \\land (y \\lor z) \\approx (x \\land y) \\lor (x \\land z)$', 'x∧(y∨z) = (x∧y)∨(x∧z)');
same(L, 'x & y = y & x', 'x∧y = y∧x');
same(L, 'x|~x = 1', 'x∨¬x = 1');
same(L, '\\Diamond\\Diamond x = \\Diamond x.', '◇◇x = ◇x');
same(L, '<><>x = <>x', '◇◇x = ◇x');
same(L, '\\neg \\left( x \\vee y \\right) &= \\neg x \\wedge \\neg y \\\\', '¬(x∨y) = ¬x∧¬y');
same(L, 'x \\vee \\top = \\top', 'x∨1 = 1');
same(L, 'x /\\ y = y /\\ x', 'x∧y = y∧x');
same(L, 'x_1 \\wedge x_{2} = x_2 \\wedge x_1', 'x₁∧x₂ = x₂∧x₁');
same(L, '\\(x \\wedge \\mathbf{0} = \\mathbf{0}\\)', 'x∧0 = 0');
same('S₃', 'x \\cdot x^{-1} = e', 'x·inv(x) = e');
same('S₃', 'x*y = y*x', 'x·y = y·x');
same('S₃', 'xy = yx', 'x·y = y·x');
same('S₃', 'x y = y x', 'x·y = y·x');
same('S₃', '(xy)z = x(yz)', '(x·y)·z = x·(y·z)');
same('S₃', '(xy)^{-1} = y^{-1}x^{-1}', 'inv(x·y) = inv(y)·inv(x)');
same('S₃', 'xy^{-1} = e', 'x·inv(y) = e');
same('S₃', 'ex = x', 'e·x = x');
same('Ring Z₄', 'x(y+z) = xy + xz', 'x·(y+z) = (x·y)+(x·z)');
same('Ring Z₄', '-xy = x(-y)', 'neg(x)·y = x·neg(y)');
same('S₃', 'x_1x_2 = x_2x_1', 'x₁·x₂ = x₂·x₁');
same('S₃', 'inv(x) x = e', 'inv(x)·x = e');
same('S₃', '(x \\cdot y)^{-1} = y^{-1} \\cdot x^{-1}', 'inv(x·y) = inv(y)·inv(x)');
same('Ring Z₄', 'x - x = 0', 'x + neg(x) = 0');
same('Ring Z₄', '-x = x \\cdot (-1)'.replace('(-1)', '(-x)'), 'neg(x) = x·neg(x)');
same('Ring Z₄', 'x \\cdot (y+z) = (x\\cdot y)+(x \\cdot z)', 'x·(y+z) = (x·y)+(x·z)');
same('Heyting chain of 4', 'x \\to y = y \\to x', 'x→y = y→x');
same('Heyting chain of 4', 'x -> y = y -> x', 'x→y = y→x');
same('Minimal CA₂', 'c_0 c_1 x = c_1 c_0 x', 'c₀(c₁(x)) = c₁(c₀(x))');
same('Minimal CA₂', 'c_{0}(d_{01} \\wedge x) = d_{0,1}', 'c₀(d₀₁∧x) = d₀₁');
same('Minimal CA₂', '\\mathsf{c}_0 x = x', 'c₀(x) = x');
same('All relations on 2 points', '(x \\circ y) \\circ z = x \\circ (y \\circ z)', '(x;y);z = x;(y;z)');
same('All relations on 2 points', '\\breve{x} ; \\mathrm{Id} = conv x', 'conv(x);Id = conv(x)');
same('Post algebra P₃', "x' = x^\\prime", '′x = ′x');
same('Post algebra P₃', "(x \\vee y)'' = x'' \\vee y''", '′′(x∨y) = (′′x)∨(′′y)');
same('Sheffer stroke', 'x | (y | y) = x \\mid x', 'x|(y|y) = x|x');
same('MV-chain Ł₃', '\\neg x \\oplus x = \\neg 0', '¬x⊕x = ¬0');
// reading twice changes nothing; what the page prints is read back as the same
for (const k in f) {
  const A = f[k];
  for (const o of A.ops)
    if (o.ar && o.ar < 4) {
      const s =
        /[A-Za-z0-9]/.test(o.name) || o.ar > 2
          ? `${o.name}(${['x', 'y', 'z'].slice(0, o.ar).join(',')}) = x`
          : o.ar === 2
            ? `x ${o.name} y = x`
            : `${o.name}x = x`;
      n++;
      try {
        const a = pe(A, s),
          b = E.typed(A, s);
        if (E.typed(A, b) !== b || pe(A, b) !== a) {
          bad++;
          console.log('TWICE', k, s, b);
        }
        if (!a.startsWith(o.name + '(')) {
          bad++;
          console.log('OP', k, s, a);
        }
      } catch (e) {
        bad++;
        console.log('OPERR', k, s, e.message);
      }
    }
}
for (const k in Q.THEORY)
  for (const s of Q.THEORY[k]) {
    n++;
    if (E.detex(s) !== s) {
      bad++;
      console.log('THEORY CHANGED', k, JSON.stringify(E.detex(s)).slice(0, 200));
    }
  }
// sentences
const S = (k, s, v) => {
  n++;
  let r;
  try {
    r = E.RUN.sentence(f[k], { src: s }).v;
  } catch (e) {
    r = 'ERR ' + e.message;
  }
  if (r !== v) {
    bad++;
    console.log('SENT', k, s, r, v);
  }
};
S('N₅', '\\forall x \\exists y (x \\wedge y = 0 \\text{ and } x \\vee y = 1)', true);
S('N₅', '\\forall x\\, \\exists y\\, \\big( (x \\wedge y = 0) \\land (x \\vee y = 1) \\big)', true);
S('M₃', 'x \\wedge y = x \\wedge z,\\ x \\vee y = x \\vee z \\Rightarrow y = z'.replace(',\\ ', ', '), false);
S('S4, fork', '\\neg (x = \\Diamond x)', false);
S('S4, fork', '\\exists x\\, \\neg (x = \\Diamond x)', true);
S('S₃', '\\forall x \\forall y (x y = y x)', false);
S('Z₄', '\\forall x \\forall y (x+y = y+x)', true);
S('Heyting chain of 3', 'x \\leq y \\iff x \\to y = x \\to x', true);
S('N₅', 'x & y = x => x | y = y', true);
S('N₅', 'x \\neq y \\implies x \\neq y', true);
// consequence, new operations, atoms, axioms
const C = (k, s, D, v) => {
  n++;
  let r;
  try {
    r = E.RUN.conseq(f[k], { D, src: s }).v;
  } catch (e) {
    r = 'ERR ' + e.message;
  }
  if (r !== v) {
    bad++;
    console.log('CONS', k, s, r, v);
  }
};
C('Heyting chain of 3', 'p, p \\to q \\models q', [2], true);
C('Heyting chain of 3', '\\vdash p \\vee (p \\to 0)', [2], false);
n++;
const o = E.addTerm(f[L], 'd(x,y) = (x \\wedge \\neg y) \\vee (\\neg x \\wedge y)');
if (o.t[1] !== 1 || o.t[0] !== 0) {
  bad++;
  console.log('TERM');
}
n++;
try {
  const B = E.fromAtoms('q', 'ab', '\\Diamond: a\\to b, b\\to b\nc_0: ab');
  if (!B.ops.some((o) => o.name === '◇') || !B.ops.some((o) => o.name === 'c₀')) {
    bad++;
    console.log(
      'ATOMS',
      B.ops.map((o) => o.name),
    );
  }
} catch (e) {
  bad++;
  console.log('ATOMS', e.message);
}
const ax = E.detex('(x \\cdot y) \\cdot z &= x \\cdot (y \\cdot z) \\\\\ne \\cdot x &= x \\\\\nx^{-1} \\cdot x &= e');
n++;
const r = Q.QRUN.prove({ ax, goal: E.detex('(x \\cdot y)^{-1} = y^{-1} \\cdot x^{-1}'), ms: 5000 });
if (r.v !== true) {
  bad++;
  console.log('PROVE', ax, r);
}
n++;
const r2 = Q.QRUN.prove({
  ax: E.detex(Q.THEORY['Cylindric algebras CA₂'][0]),
  goal: E.detex('c_0 c_1 x = c_1 c_0 x'),
  ms: 5000,
});
if (r2.v !== true) {
  bad++;
  console.log('CA', r2);
}
const P = (th, g, v, ax) => {
  n++;
  let r;
  try {
    r = Q.QRUN.prove({ ax: ax ?? E.detex(Q.THEORY[th][0]), goal: E.detex(g), ms: 6000 }).v;
  } catch (e) {
    r = 'ERR ' + e.message;
  }
  if (r !== v) {
    bad++;
    console.log('AX', th, g, r);
  }
};
P('Groups', '(xy)^{-1} = y^{-1}x^{-1}', true);
P('Groups', 'ex = xe', true);
const R = (th, rel, v) => {
  n++;
  let r;
  try {
    r = Q.QRUN.present({ ax: Q.THEORY[th][0], rel: E.detex(rel), ms: 4000 }).n;
  } catch (e) {
    r = 'ERR ' + e.message;
  }
  if (r !== v) {
    bad++;
    console.log('REL', th, rel, r);
  }
};
R('Groups', 'aa = e\nbbb = e\nabab = e', 6);
R('Groups', 'a a = e\nb b b b = e\n(a b) (a b) = e', 8);
R('Groups', 'a·a = e\nb·(b·b) = e\n(a·b)·(a·b) = e', 6);
R('Groups', 'aaaaa=e', 5);
P(null, 'xe = x', true, 'ex = x\nx·y = y·x');
P(null, 'one·one = one', true, 'one·x = x');
P('Groups', 'ab = ba', false);
P('Groups', 'x(yz) = (x y) z', true);
P('Groups', 'e e = e', true);
P('Groups with x² = e', 'xy = yx', true);
P('Rings', 'x(y+z) = xy + xz', true);
P('Rings', '(-x)y = -(xy)', true);
P('Relation algebras', 'conv conv x = x', true);
P('Cylindric algebras CA₂', 'c_0 c_0 x = c_0 x', true);
P('S4 algebras', '\\Diamond\\Diamond x = \\Diamond x', true);
P('Steiner quasigroups', 'xy = yx', true);
P(null, 'f f f x = f x', true, 'f(f(x)) = x');
P(null, 'x e = x', true, 'e x = x\nx·y = y·x');
P('Lattices', 'xy = yx', 'ERR Write an operation between the variables of “xy” in “xy = yx”.');
for (const [k, s] of [
  ['N₅', 'xy = yx'],
  ['S₃', 'x( = y'],
  [L, '\\foo x = x'],
  ['S₃', 'x^2 = e'],
  ['S₃', 'x \\cdot \\frac{x}{y} = e'],
  [L, 'x \\wedge = y'],
  ['S₃', 'x ∧ y = x'],
  ['N₅', 'x = 0 ∧ y = 1'],
]) {
  try {
    E.parseEq(f[k], s);
    console.log('accepted', s);
  } catch (e) {
    let m = e.message;
    try {
      E.sentence(f[k], s);
    } catch (x) {
      m += ' | sentence: ' + x.message;
    }
    console.log('message for', s, '→', m);
  }
}
// an operation on a Boolean algebra given value by value
{
  const go = (at, s) => {
      try {
        const X = E.fromAtoms('t', at, s);
        return X.ops
          .slice(5)
          .map((o) => o.name + '/' + o.ar + ' ' + [...o.t].map((v) => X.labels[v]).join(' '))
          .join(' | ');
      } catch (e) {
        return 'ERR';
      }
    },
    is = (at, s, w) => {
      n++;
      const g = go(at, s);
      if (g !== w) {
        bad++;
        console.log('BAD values', s, '→', g, 'expected', w);
      }
    };
  is('ab', 'f(0) = 0\nf(a) = b\nf(b) = 1\nf(1) = 1', 'f/1 0 b 1 1');
  is('ab', 'f(a) = b', 'f/1 0 b 0 0');
  is('ab', 'f(a) = b, f(b) = a∨b; f(1)=0', 'f/1 0 b 1 0');
  is('ab', 'f = 0 b a 1', 'f/1 0 b a 1');
  is('ab', 'f(a,b) = 1', 'f/2 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0');
  is('ab', 'f(x) = b', 'f/1 b b b b');
  is('abc', 'f(ab) = c', 'f/1 0 0 0 c 0 0 0 0');
  is('ab', '◇: a→, b→b\nf(a∨b) = a\nd01 = a', '◇/1 0 0 b b | f/1 0 0 0 a | d₀₁/0 a');
  for (const s of ['f(a) = b\nf(a) = a', 'f(a) = b\nf(a,b) = a', 'f(x) = c', 'f(a) = ', 'f() = a', 'f(a) = b\nf: a→b'])
    is('ab', s, 'ERR');
  // all 256 unary functions on 4 elements come out as written
  const V = ['0', 'a', 'b', 'ab'];
  for (let c = 0; c < 256; c++) {
    const t = [c & 3, (c >> 2) & 3, (c >> 4) & 3, c >> 6];
    n++;
    const X = E.fromAtoms('t', 'ab', V.map((x, i) => `f(${x}) = ${V[t[i]]}`).join('\n')).ops[5].t;
    if (t.some((v, i) => X[i] !== v)) {
      bad++;
      console.log('BAD function', t);
    }
  }
}
console.log('checks', n, 'bad', bad);
