// The examples against their axioms and against amalgamation results from the literature.
const E = require('../engine.js')();
const X = {};
for (const l of Object.values(E.EXL)) for (const [k, , , f] of l) X[k] = f();
let n = 0,
  bad = 0;
const chk = (k, yes, no = []) => {
  for (const e of yes) {
    n++;
    if (!E.holds(X[k], e).ok) {
      bad++;
      console.log('FAILS', k, e);
    }
  }
  for (const e of no) {
    n++;
    if (E.holds(X[k], e).ok) {
      bad++;
      console.log('UNEXPECTEDLY HOLDS', k, e);
    }
  }
};
const lat = ['x∨y=y∨x', 'x∧y=y∧x', 'x∨(y∨z)=(x∨y)∨z', 'x∧(y∧z)=(x∧y)∧z', 'x∨(x∧y)=x', 'x∧(x∨y)=x'],
  dist = 'x∧(y∨z)=(x∧y)∨(x∧z)',
  mod = 'x∧(y∨(x∧z))=(x∧y)∨(x∧z)',
  ba = [...lat, dist, 'x∨¬x=1', 'x∧¬x=0'];
for (const k of ['2-element lattice', 'Chain of 4', 'Cube 2³', 'Divisors of 12', 'Free distributive lattice on 3'])
  chk(k, [...lat, dist]);
chk('M₃', [...lat, mod], [dist]);
chk('N₅', lat, [mod]);
chk('M₃,₃', [...lat, mod], [dist]);
chk('Fano plane', [...lat, mod], [dist]);
chk('Partitions of 4 points', lat, [mod]);
const orth = ['¬¬x=x', 'x∨¬x=1', 'x∧¬x=0', '¬(x∨y)=¬x∧¬y'],
  om = 'x∨(¬x∧(x∨y))=x∨y';
chk('Ortholattice O₆', [...lat, ...orth], [om]);
chk('Orthomodular lattice MO₂', [...lat, ...orth, om], [dist]);
const dia = ['◇0=0', '◇(x∨y)=◇x∨◇y'],
  s4 = ['x∨◇x=◇x', '◇◇x=◇x'],
  b = 'x∧◇¬◇x=0';
chk('Boolean algebra, 4 elements', ba);
for (const k of ['S5, cluster of 2', 'S5, cluster of 3']) chk(k, [...ba, ...dia, ...s4, b]);
for (const k of ['S4, chain of 2', 'S4, chain of 3', 'S4, fork']) chk(k, [...ba, ...dia, ...s4], [b]);
chk('GL, chain of 3', [...ba, ...dia, '◇x=◇(x∧¬◇x)'], ['x∨◇x=◇x']);
chk('K, one arrow', [...ba, ...dia], ['◇1=1']);
for (const k of ['Difference logic, 2 points', 'Difference logic, 3 points'])
  chk(k, [...ba, ...dia, b, '(x∨◇x)∨◇◇x=x∨◇x'], ['x∨◇x=◇x']);
chk('Tense algebra, chain of 2', [
  ...ba,
  'F(0)=0',
  'P(0)=0',
  'F(x∨y)=F(x)∨F(y)',
  'P(x∨y)=P(x)∨P(y)',
  'x∧F(¬P(x))=0',
  'x∧P(¬F(x))=0',
]);
chk('Closure operator, no CEP', [...ba, '◇0=0', 'x∨◇x=◇x', '◇◇x=◇x'], ['◇(x∨y)=◇x∨◇y']);
// cylindric axioms C1-C7 for n=2
const cyl = [];
for (const c of ['c₀', 'c₁']) cyl.push(`${c}(0)=0`, `x∨${c}(x)=${c}(x)`, `${c}(x∧${c}(y))=${c}(x)∧${c}(y)`);
cyl.push('c₀(c₁(x))=c₁(c₀(x))');
chk('Diagonal-free, n = 2', [...ba, ...cyl]);
chk('Cylindric set algebra, n = 2', [
  ...ba,
  ...cyl,
  'c₀(d₀₁)=1',
  'c₁(d₀₁)=1',
  'c₀(d₀₁∧x)∧c₀(d₀₁∧¬x)=0',
  'c₁(d₀₁∧x)∧c₁(d₀₁∧¬x)=0',
]);
// Tarski's relation algebra axioms
const ra = [
  ...ba,
  'x;(y;z)=(x;y);z',
  '(x∨y);z=(x;z)∨(y;z)',
  'x;Id=x',
  'conv(conv(x))=x',
  'conv(x∨y)=conv(x)∨conv(y)',
  'conv(x;y)=conv(y);conv(x)',
  '(conv(x);¬(x;y))∨¬y=¬y',
];
for (const k of [
  'All relations on 2 points',
  'Point algebra',
  'Pentagon relation algebra',
  'Subsets of Z₃',
  'McKenzie’s relation algebra',
])
  chk(k, ra);
const hey = [...lat, 'x→x=y→y', 'x∧(x→y)=x∧y', 'y∧(x→y)=y', 'x→(y∧z)=(x→y)∧(x→z)', '0∧x=0'];
for (const k of ['Heyting chain of 3', 'Heyting chain of 4']) chk(k, [...hey, '(x→y)∨(y→x)=x→x'], ['((x→y)→x)→x=x→x']);
for (const k of ['Heyting algebra 2² ⊕ 1', 'Heyting algebra 2³ ⊕ 1']) chk(k, hey, ['(x→y)∨(y→x)=x→x']);
chk('Hilbert algebra, chain of 3', ['x→x=1', 'x→(y→x)=1', '(x→(y→z))→((x→y)→(x→z))=1'], ['((x→y)→x)→x=1']);
chk('Implication algebra', ['(x→y)→x=x', '(x→y)→y=(y→x)→x', 'x→(y→z)=y→(x→z)']);
const pa = [...lat, dist, 'x∧¬(x∧y)=x∧¬y', 'x∧¬0=x', '¬¬0=0', '¬0=1'];
chk('p-algebra 𝐁₁', [...pa, '¬x∨¬¬x=1'], ['x∨¬x=1']);
chk('p-algebra 𝐁₂', [...pa, '(¬(x∧y)∨¬(¬x∧y))∨¬(x∧¬y)=1'], ['¬x∨¬¬x=1']);
chk('p-algebra 𝐁₃', pa, ['(¬(x∧y)∨¬(¬x∧y))∨¬(x∧¬y)=1']);
const dm = [...lat, dist, '¬¬x=x', '¬(x∨y)=¬x∧¬y'],
  kl = '(x∧¬x)∧(y∨¬y)=x∧¬x';
for (const k of ['Kleene algebra K₃']) chk(k, [...dm, kl], ['x∨¬x=1']);
chk('De Morgan algebra, 4 elements', dm, [kl]);
chk('Belnap bilattice FOUR', [
  ...dm,
  'x⊕y=y⊕x',
  'x⊕(y⊕z)=(x⊕y)⊕z',
  'x⊕(x⊗y)=x',
  'x⊗(x⊕y)=x',
  '¬(x⊗y)=¬x⊗¬y',
  '¬(x⊕y)=¬x⊕¬y',
  'x∧(y⊕z)=(x∧y)⊕(x∧z)',
  'x⊗(y∨z)=(x⊗y)∨(x⊗z)',
]);
chk(
  'Weak Kleene WK₃',
  ['x∨y=y∨x', 'x∧x=x', 'x∨x=x', 'x∨(y∨z)=(x∨y)∨z', 'x∧(y∧z)=(x∧y)∧z', '¬(x∨y)=¬x∧¬y', dist],
  ['x∨(x∧y)=x'],
);
const mv = ['x⊕y=y⊕x', 'x⊕(y⊕z)=(x⊕y)⊕z', 'x⊕0=x', '¬¬x=x', 'x⊕¬0=¬0', '¬(¬x⊕y)⊕y=¬(¬y⊕x)⊕x'];
chk('MV-chain Ł₃', [...mv, '(x⊕x)⊕x=x⊕x'], ['x⊕x=x']);
chk('MV-chain Ł₄', mv, ['(x⊕x)⊕x=x⊕x']);
chk('Łukasiewicz logic Ł₃', [...lat, '(x→y)→y=x∨y', '¬x→¬y=y→x', 'x→(y→z)=y→(x→z)']);
for (const k of ['Sugihara chain S₃', 'Sugihara chain S₄'])
  chk(k, [...dm, kl, 'x→y=¬y→¬x', 'x→(y→z)=y→(x→z)', '(x→x)∧x=x∧(x→x)', 'x→(x→y)=x→y'], ['x→x=y→y']);
chk('Nelson algebra N₃', [...dm, kl, 'x→x=y→y', 'x∧(x→y)=x∧(¬x∨y)', 'x→(y→z)=(x∧y)→z', 'x→(y∧z)=(x→y)∧(x→z)']);
const ab = ['x+y=y+x', 'x+(y+z)=(x+y)+z', 'x+0=x'],
  inv = 'x+neg(x)=0';
for (const k of ['Z₃', 'Z₄', 'Z₆']) chk(k, [...ab, inv]);
chk('Klein four-group', [...ab, 'x+x=0']);
const gp = ['x·(y·z)=(x·y)·z', 'x·e=x', 'x·inv(x)=e'];
for (const k of ['S₃', 'D₄', 'Quaternion group Q₈', 'A₄']) chk(k, gp, ['x·y=y·x']);
chk('Affine Z₃: x − y + z', ['p(x,x,y)=y', 'p(x,y,y)=x', 'p(x,y,x)=p(p(x,y,y),y,x)']);
const rg = [...ab, inv, 'x·(y·z)=(x·y)·z', 'x·(y+z)=(x·y)+(x·z)', '(x+y)·z=(x·z)+(y·z)'];
chk('Ring Z₄', [...rg, 'x·y=y·x']);
chk('Field F₄', [...rg, 'x·y=y·x', '((x·x)·x)·x=x']);
chk('Triangular 2 × 2 matrices', rg, ['x·y=y·x']);
chk('All 2 × 2 matrices', rg, ['x·y=y·x']);
const as = 'x·(y·z)=(x·y)·z';
chk('Rectangular band 2 × 2', [as, 'x·x=x', '(x·y)·x=x'], ['x·y=x', 'x·y=y']);
chk('Left zero band', ['x·y=x']);
chk('Flip-flop monoid', [as, 'x·x=x', '(x·y)·x=x·y']);
chk('Brandt semigroup B₂', [as, '(x·x)·x=x·x', '((x·y)·x)·(y·x)=((x·y)·x)·(y·x)'], ['x·x=x']);
chk('Perkins’ semigroup', [as]);
chk('Maps on 2 points', [as]);
chk('Maps on 3 points', [as]);
const st = ['x·x=x', 'x·y=y·x', 'x·(x·y)=y'];
const medial = '(x·y)·(z·w)=(x·z)·(y·w)';
chk('Steiner quasigroup of order 3', [...st, medial]);
chk('Steiner quasigroup of order 7', st, [medial]);
chk('Quandle of order 4', ['x·x=x', '(x·y)·z=(x·z)·(y·z)'], ['x·y=x']);
chk('Loop of order 5', ['x·e=x', 'e·x=x'], [as]);
{
  const A = X['Loop of order 5'],
    t = A.ops[0].t;
  for (let i = 0; i < 5; i++) {
    n += 2;
    if (new Set(t.slice(5 * i, 5 * i + 5)).size < 5 || new Set([0, 1, 2, 3, 4].map((j) => t[5 * j + i])).size < 5) {
      bad++;
      console.log('not Latin');
    }
  }
}
{
  const A = X['Quandle of order 4'],
    t = A.ops[0].t;
  for (let y = 0; y < 4; y++) {
    n++;
    if (new Set([0, 1, 2, 3].map((x) => t[4 * x + y])).size < 4) {
      bad++;
      console.log('quandle: right translation not a bijection');
    }
  }
}
chk('Median on a chain of 3', [
  'm(x,x,y)=x',
  'm(x,y,z)=m(y,x,z)',
  'm(x,y,z)=m(z,y,x)',
  'm(m(x,w,y),w,z)=m(x,w,m(y,w,z))',
]);
chk('Dual discriminator on 3', ['q(x,x,y)=x', 'q(x,y,x)=x', 'q(y,x,x)=x']);
chk('Rock, paper, scissors', ['x·x=x', 'x·y=y·x'], [as]);
// McKenzie: compare with the table in Hirsch, Jackson and Kowalski (arXiv 1606.09140) and test the short nonrepresentability argument's hypotheses
{
  const A = X['McKenzie’s relation algebra'],
    c = A.ops.find((o) => o.name === ';').t,
    a = 2,
    av = 4,
    b = 8,
    at = (x, y) => c[x * 16 + y];
  const T = [
    [a, a, a],
    [a, av, 15],
    [a, b, a | b],
    [av, a, 15],
    [av, av, av],
    [av, b, av | b],
    [b, a, a | b],
    [b, av, av | b],
    [b, b, 7],
  ];
  for (const [x, y, z] of T) {
    n++;
    if (at(x, y) !== z) {
      bad++;
      console.log('McK', x, y, at(x, y), z);
    }
  }
}
// known amalgamation results
const V = (k) => {
  const r = E.run('vprofile', X[k], { cap: 20000 }).rows;
  return Object.fromEntries(r.map((x) => [x.title, x.v]));
};
const AP = {
  'Chain of 4': true,
  'M₃': false,
  'N₅': false,
  'M₃,₃': false,
  'Fano plane': false,
  'Partitions of 4 points': false,
  'Cube 2³': true,
  'p-algebra 𝐁₁': true,
  'p-algebra 𝐁₂': true,
  'p-algebra 𝐁₃': false,
  'Heyting chain of 3': true,
  'Heyting chain of 4': false,
  'Heyting algebra 2² ⊕ 1': true,
  'Heyting algebra 2³ ⊕ 1': false,
  'S5, cluster of 2': true,
  'S5, cluster of 3': false,
  'Free distributive lattice on 3': true,
};
let ok = 0;
for (const [k, v] of Object.entries(AP)) {
  const r = V(k)['Amalgamation property'];
  n++;
  if (r === v) ok++;
  else {
    bad++;
    console.log('AP differs', k, r);
  }
}
console.log('AP agrees with the literature on', ok, 'of', Object.keys(AP).length);
console.log(n, 'checks,', bad, 'problems');
