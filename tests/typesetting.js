// Letters, indices and powers in all texts: nothing is lost, and the article “a” is not taken for a letter.
const { math, htmlOf, svgOf } = require('../math.js'),
  E = require('../engine.js')();
let n = 0,
  bad = 0;
const no = (...x) => {
  bad++;
  if (bad < 25) console.log('BAD', ...x);
};
const LOWS = /[₀-₉₊₋ᵢⱼₖₘₙₛₓ⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ᵏⁿᵐⁱ]/,
  strip = (s) => s.replace(/<[^>]*>/g, '').replace(/&#(\d+);/g, (_, c) => String.fromCharCode(c));
// nothing is lost or added, and no small sign is left in the running text
const same = (s, l) => {
  n++;
  const T = math(s, l);
  if (T.map((x) => x[2] ?? x[1]).join('') !== s) no('changed', s, T.map((x) => x[2] ?? x[1]).join(''));
  if (T.some((x) => x[0] === 't' && (LOWS.test(x[1]) || /Alg[⊨]|𝔄\^\d/u.test(x[1])))) no('left over', s);
  if (strip(htmlOf(T)) !== T.map((x) => x[1]).join('') || strip(svgOf(T)) !== T.map((x) => x[1]).join(''))
    no('html', s);
};
const show = (s, l) =>
  math(s, l)
    .map(([k, v]) =>
      k === 't'
        ? v
        : k === 'v'
          ? `‹${v}›`
          : k === 'd'
            ? `_{${v}}`
            : k === 'u'
              ? `^{${v}}`
              : k === 'c'
                ? ', '
                : ` ${v} `,
    )
    .join('');
const is = (s, w, l) => {
  n++;
  const g = show(s, l);
  if (g !== w) no(s, '→', g, 'expected', w);
};
is('Here Alg⊨ is SP(𝔄) and Algₘ is a class.', 'Here Alg_{⊨} is SP(𝔄) and Alg_{m} is a class.');
is('𝔄^[k], 𝔄^12 and 𝔄ᵏ', '𝔄^{[k]}, 𝔄^{12} and 𝔄^{k}');
is('pᵢ(x,x,y) = pᵢ₊₁(x,y,y)', '‹p›_{i}(‹x›, ‹x›, ‹y›) = ‹p›_{i+1}(‹x›, ‹y›, ‹y›)');
is('It separates 0 from a and b, not a from 1.', 'It separates 0 from ‹a› and ‹b›, not ‹a› from 1.');
is('a homomorphism that designates a designates b', 'a homomorphism that designates ‹a› designates ‹b›');
is(
  'V(𝔄) has a 4-element member, a k-ary term and a Maltsev term.',
  'V(𝔄) has a 4-element member, a ‹k›-ary term and a Maltsev term.',
);
is('a ∨ b = b', '‹a› ∨ ‹b› = ‹b›');
is('It is a.', 'It is ‹a›.');
is('(0,a) to 0', '(0, ‹a›) to 0');
is('On {0, ab, c, 1} the element ab is above a.', 'On {0, ‹ab›, ‹c›, 1} the element ‹ab› is above ‹a›.');
is('It may be a good example, as in the book.', 'It may be a good example, as in the book.');
is('Baker’s algebra x∧(y∨z), p-algebra', 'Baker’s algebra ‹x› ∧ (‹y› ∨ ‹z›), ‹p›-algebra');
is('Subspaces of Z₂³ and M₃,₃', 'Subspaces of Z_{2}^{3} and M_{3,3}');
is('9,934 elements (20,000)', '9,934 elements (20,000)');
is('M. Campercholi and D. Vaggione', 'M. Campercholi and D. Vaggione');
is('D = {1}', '‹D› = {1}');
is('p7', '‹p›_{7}', true);
is('c₀', '‹c›_{0}', true);
is('conv', 'conv', true);
is('eab', '‹eab›', true);
is('13·24', '13·24', true);
is('−i', '−‹i›', true);
is('This is a .ua file, e.g. from UACalc', 'This is a .ua file, e.g. from UACalc');
is('x⁻¹·x = e', '‹x›^{−1}·‹x› = ‹e›');
is('S5 operators, S4 and SI₁', 'S5 operators, S4 and SI_{1}');
// every example: names, descriptions, labels, operations and the texts of a few questions
for (const [, l] of Object.entries(E.EXL))
  for (const [k, size, w, f] of l) {
    same(k);
    same(w || '');
    const A = f();
    for (const x of A.labels || []) same(x, true);
    for (const o of A.ops) same(o.name, true);
    if (size <= 16)
      for (const t of ['vcep', 'dual', 'subvar', 'axioms', 'types', 'decomp']) {
        let r;
        try {
          r = E.run(t, A, { cap: 3000, k: 2 });
        } catch {
          continue;
        }
        const walk = (x) => {
          if (typeof x === 'string') same(x);
          else if (Array.isArray(x)) x.forEach(walk);
        };
        for (const y of [r, ...(r.rows || [])]) {
          walk(y.title);
          walk(y.lines);
          walk(y.terms);
        }
      }
  }
// the logics, their theories and the published results
{
  const walk = (x) => {
      if (typeof x === 'string') same(x);
      else if (Array.isArray(x)) x.forEach(walk);
    },
    all = (r) => {
      for (const y of [r, ...(r.rows || [])]) {
        walk(y.title);
        walk(y.lines);
        walk(y.terms);
      }
      const m = r.mean;
      if (m) {
        m.el.rows.forEach((x) => same(x.f));
        m.mt.rows.forEach((x) => {
          same(x.S);
          x.v.forEach((v) => same(v, true));
        });
        if (m.th && m.th.names) walk(m.th.names);
      }
    };
  for (const [g, l] of E.LOGICS) {
    same(g);
    for (const [name, ex, d, note, o = {}] of l) {
      same(name);
      same(note);
      const A = {
          ...Object.values(E.EXL)
            .flat()
            .find((x) => x[0] === ex)[3](),
          name: ex,
        },
        L = A.labels || E.range(A.n).map(String),
        D = d.map((s) => L.indexOf(s)),
        p = { D, k: 1, cap: 3000 };
      for (const q of [
        {},
        { src: A.ops.some((o) => o.name === '∨') ? 'p ∨ q' : 'p' },
        { mode: 'gen' },
        ...(o.cond ? [{ mode: 'cond', cond: o.cond }] : []),
      ])
        all(E.run('mean', A, { ...p, ...q }));
      for (const s of E.subs(A)
        .filter((s) => s.length)
        .slice(0, 4))
        all(E.run('theoryOf', A, { ...p, B: E.subAlg(A, s, 'S') }));
      for (const src of ['p ⊨ p', 'x = y ⇒ y = x']) all(E.run('transl', A, { ...p, src }));
    }
  }
  for (const [g, l] of require('../known.js')(E)) {
    same(g);
    for (const x of l) {
      same(x.s);
      same(x.src[0]);
      same(x.want);
    }
  }
  is('F/∼ and Alg⊨, with x Δ₀ y', 'F/∼ and Alg_{⊨}, with ‹x› Δ_{0} ‹y›');
}
if (process.argv[2]) {
  const S = new Set(),
    walk = (r) => {
      if (typeof r === 'string') S.add(r);
      else if (r && typeof r === 'object') for (const v of Object.values(r)) walk(v);
    };
  for (const o of JSON.parse(require('fs').readFileSync(process.argv[2], 'utf8'))) (walk(o.r), walk(o.parts));
  for (const s of S) {
    same(s);
    same(s, true);
  }
}
console.log('typesetting', n, 'bad', bad);
