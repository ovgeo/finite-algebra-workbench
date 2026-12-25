/* Published results that this page can work out for itself. Each entry: statement, source, and how to recompute it.
   a: example, o: only these operations, t and p: the question and its parameters, get: what to read off the answer, want: what the source says. */
function published(E) {
  const AR = 'arXiv:1305.3530, Table 1',
    MR = ['G. Metcalfe and C. Röthlisberger, ' + AR, 'https://arxiv.org/abs/1305.3530'],
    GL = ['G. Grätzer and H. Lakser, Trans. AMS 156 (1971)', 'https://doi.org/10.1090/S0002-9947-1971-0274359-9'],
    MK = [
      'L. Maksimova (1977); list in L. Darnière and M. Junker, arXiv:1001.1663, §2',
      'https://arxiv.org/abs/1001.1663',
    ],
    oe = (n) => ['OEIS ' + n, 'https://oeis.org/' + n];
  const sizes = (k, cap = 20000) => ({
      t: 'spec',
      p: { cap },
      get: (r) =>
        [...r.lines[0].matchAll(/\| = ([\d,]+)/g)]
          .map((m) => m[1].replace(/,/g, ''))
          .slice(0, k)
          .join(', '),
    }),
    free = (k) => ({
      t: 'free',
      p: { k, cap: 100000 },
      get: (r) => (/^([\d,]+) element/.exec(r.lines[0]) || [])[1]?.replace(/,/g, ''),
    }),
    yn = (v) => (v === true ? 'yes' : v === false ? 'no' : 'undecided');
  const ap = { t: 'vcep', p: { cap: 20000 }, get: (r) => 'AP ' + yn(r.v2) },
    cepap = { t: 'vcep', p: { cap: 20000 }, get: (r) => 'CEP ' + yn(r.v) + ', AP ' + yn(r.v2) },
    sc = { t: 'sc', p: { cap: 20000 }, get: (r) => yn(r.v) },
    prim = { t: 'primality', p: { cap: 20000 }, get: (r) => yn(r.rows.find((x) => x.title === 'Primal').v) };
  const logic = (D, conn, ...T) => ({
      t: 'logic',
      p: { D, conn, cap: 20000, k: 1, s: 1 },
      get: (r) => T.map((t) => yn(r.rows.find((x) => x.title.startsWith(t)).v)).join(', '),
    }),
    mean = (p, get) => ({ t: 'mean', p: { src: '', mode: 'all', cond: '', cap: 20000, ...p }, get }),
    rowv =
      (...T) =>
      (r) =>
        T.map((t) => yn(r.rows.find((x) => x.title === t).v)).join(', ');
  const count = (ops, eqs, ns, extra = {}) => ({
    t: 'search',
    p: ns.map((n) => ({
      n,
      ops: ops.map(([name, ar]) => ({ name, ar })),
      eqs,
      idem: false,
      comm: false,
      cond: {},
      stop: 0,
      cap: 1500,
      ...extra,
    })),
    get: (r) => r.map((x) => (x.complete ? x.found : '?')).join(', '),
  });
  const A3 = 'algebras of three-valued Łukasiewicz logic';
  return [
    [
      'Sizes of free algebras',
      [
        {
          s: 'The free distributive lattices on 1, 2, 3, 4 and 5 generators have 1, 4, 18, 166 and 7579 elements.',
          src: oe('A007153'),
          a: '2-element lattice',
          ...sizes(5),
          want: '1, 4, 18, 166, 7579',
        },
        {
          s: 'The free Boolean algebra on n generators has 2ᵐ elements, where m = 2ⁿ.',
          src: ['BS IV §1, Exercise 7'],
          a: 'Boolean algebra, 2 elements',
          ...sizes(3, 5000),
          want: '4, 16, 256',
        },
        {
          s: 'The free modular lattice on 3 generators has 28 elements. It already belongs to the variety of M₃.',
          src: ['R. Dedekind; ' + MR[0], MR[1]],
          a: 'M₃',
          ...free(3),
          want: '28',
        },
        {
          s: 'In the variety of N₅, the free lattice on 3 generators has 99 elements.',
          src: MR,
          a: 'N₅',
          ...free(3),
          want: '99',
        },
        {
          s: 'The free De Morgan algebra on 2 generators has 168 elements.',
          src: MR,
          a: 'De Morgan algebra, 4 elements',
          ...free(2),
          want: '168',
        },
        {
          s: 'The free De Morgan lattice on 2 generators has 166 elements.',
          src: MR,
          a: 'De Morgan algebra, 4 elements',
          o: ['∨', '∧', '¬'],
          ...free(2),
          want: '166',
        },
        {
          s: 'The free Kleene lattices on 1 and 2 generators have 4 and 82 elements.',
          src: oe('A007154'),
          a: 'Kleene algebra K₃',
          o: ['∨', '∧', '¬'],
          ...sizes(2),
          want: '4, 82',
        },
        {
          s: 'The free Stone algebra on 1 generator has 6 elements.',
          src: MR,
          a: 'p-algebra 𝐁₁',
          ...free(1),
          want: '6',
        },
        {
          s: `Among the ${A3}, the free one on 1 generator has 12 elements.`,
          src: MR,
          a: 'Łukasiewicz logic Ł₃',
          ...free(1),
          want: '12',
        },
        {
          s: 'With → as the only operation, the free one on 2 generators has 40 elements.',
          src: MR,
          a: 'Łukasiewicz logic Ł₃',
          o: ['→'],
          ...free(2),
          want: '40',
        },
        {
          s: 'For the implication and negation of the three-element Sugihara chain, the free algebra on 2 generators has 264 elements.',
          src: MR,
          a: 'Sugihara chain S₃',
          o: ['→', '¬'],
          ...free(2),
          want: '264',
        },
        {
          s: 'The free median algebras on 1 to 5 generators have 1, 2, 4, 12 and 81 elements, as many as there are self-dual monotone Boolean functions.',
          src: oe('A001206'),
          a: '2-element majority algebra',
          ...sizes(5),
          want: '1, 2, 4, 12, 81',
        },
      ],
    ],
    [
      'Amalgamation and congruence extension',
      [
        {
          s: 'All varieties of pseudocomplemented distributive lattices have the CEP, and 𝐁₂ generates one with the AP.',
          src: GL,
          a: 'p-algebra 𝐁₂',
          ...cepap,
          want: 'CEP yes, AP yes',
        },
        { s: 'From 𝐁₃ on, the AP fails.', src: GL, a: 'p-algebra 𝐁₃', ...cepap, want: 'CEP yes, AP no' },
        {
          s: 'The variety of the three-element Heyting chain has the AP. It is one of exactly eight varieties of Heyting algebras that do.',
          src: MK,
          a: 'Heyting chain of 3',
          ...ap,
          want: 'AP yes',
        },
        {
          s: 'The variety of the Heyting algebra 2² ⊕ 1 is another of the eight.',
          src: MK,
          a: 'Heyting algebra 2² ⊕ 1',
          ...ap,
          want: 'AP yes',
        },
        {
          s: 'The variety of the four-element Heyting chain is not among them.',
          src: MK,
          a: 'Heyting chain of 4',
          ...ap,
          want: 'AP no',
        },
        { s: 'Neither is the variety of 2³ ⊕ 1.', src: MK, a: 'Heyting algebra 2³ ⊕ 1', ...ap, want: 'AP no' },
        {
          s: 'A variety of MV-algebras generated by one chain has the AP.',
          src: ['A. Di Nola and A. Lettieri; see arXiv:2512.01600, Theorem 17', 'https://arxiv.org/abs/2512.01600'],
          a: 'MV-chain Ł₃',
          ...ap,
          want: 'AP yes',
        },
      ],
    ],
    [
      'Structural completeness',
      [
        { s: 'Stone algebras are structurally complete.', src: MR, a: 'p-algebra 𝐁₁', ...sc, want: 'yes' },
        { s: 'The quasivariety of 𝐁₂ is structurally complete.', src: MR, a: 'p-algebra 𝐁₂', ...sc, want: 'yes' },
        {
          s: 'The quasivarieties of M₃ and N₅ are structurally complete. Here N₅:',
          src: MR,
          a: 'N₅',
          ...sc,
          want: 'yes',
        },
        {
          s: 'Three-valued Łukasiewicz logic is not structurally complete.',
          src: MR,
          a: 'Łukasiewicz logic Ł₃',
          ...sc,
          want: 'no',
        },
        { s: 'Its implicational fragment is.', src: MR, a: 'Łukasiewicz logic Ł₃', o: ['→'], ...sc, want: 'yes' },
      ],
    ],
    [
      'Primal algebras',
      [
        {
          s: 'The Post algebras are primal. Here the one with three elements:',
          src: ['BS IV §10, Example 2'],
          a: 'Post algebra P₃',
          ...prim,
          want: 'yes',
        },
        {
          s: 'The ring ℤ/(p) with 1 is primal for every prime p. Here p = 3:',
          src: ['BS IV §10, Example 1'],
          A: () =>
            E.mk('Ring Z₃ with 1', 3, [
              ['+', 2, (x, y) => (x + y) % 3],
              ['·', 2, (x, y) => (x * y) % 3],
              ['neg', 1, (x) => (3 - x) % 3],
              ['0', 0, () => 0],
              ['1', 0, () => 1],
            ]),
          ...prim,
          want: 'yes',
        },
      ],
    ],
    [
      'Logics',
      [
        {
          s: 'Classical propositional logic has a deduction theorem, the Beth property and interpolation.',
          src: ['UAL 5.1'],
          a: 'Boolean algebra, 2 elements',
          ...logic([1], '∇', 'Deduction theorem', 'Beth definability', 'Interpolation for ⊨'),
          want: 'yes, yes, yes',
        },
        {
          s: 'Its Lindenbaum algebras are the free Boolean algebras. With 2 atoms there are 16 elements.',
          src: ['UAL 3.3.38, 5.1.2'],
          a: 'Boolean algebra, 2 elements',
          ...mean({ D: [1], k: 2 }, (r) => String(r.alg.n)),
          want: '16',
        },
        {
          s: 'Łukasiewicz logic Ł₃ lacks interpolation for →, even inside single models.',
          src: ['UAL 4.4.13'],
          a: 'Łukasiewicz logic Ł₃',
          ...logic([2], '→', 'Interpolation for →', 'Weak (modelwise)'),
          want: 'no, no',
        },
        {
          s: 'The free monadic algebra on n generators has 2ᵐ elements, where m = 2ⁿ · 2ᵏ and k = 2ⁿ − 1. So the Lindenbaum algebra of S5 with one atom has 16 elements.',
          src: ['H. Bass, Proc. AMS 9 (1958)', 'https://doi.org/10.1090/S0002-9939-1958-0094308-5'],
          a: 'S5, cluster of 2',
          ...mean({ D: [3], k: 1 }, (r) => String(r.alg.n)),
          want: '16',
        },
        {
          s: 'Inquisitive logic is not closed under substitution, because the double negation law holds for atoms only.',
          src: [
            'I. Ciardelli and F. Roelofsen, J. Philos. Logic 40 (2011)',
            'https://doi.org/10.1007/s10992-010-9142-6',
          ],
          a: 'Heyting algebra 2² ⊕ 1',
          ...mean({ D: [4], k: 1, mode: 'cond', cond: '¬¬x = x' }, rowv('Syntactical substitution property')),
          want: 'no',
        },
        {
          s: 'First-order logic has the conditional substitution property but not the semantical one. Here with two variables, unary relations and a base of 2:',
          src: ['UAL 3.3.13–3.3.17'],
          a: 'Cylindric set algebra, n = 2',
          ...mean(
            { D: [15], k: 1, mode: 'cond', cond: 'c₁(x) = x' },
            rowv('Conditional semantical substitution property', 'Semantical substitution property'),
          ),
          want: 'yes, no',
        },
      ],
    ],
    [
      'Relation algebras',
      [
        {
          s: 'McKenzie’s 16-element algebra satisfies Tarski’s axioms but is not representable.',
          src: ['R. McKenzie, Michigan Math. J. 17 (1970)'],
          a: 'McKenzie’s relation algebra',
          t: 'axioms',
          p: {},
          get: (r) => yn(r.v) + ', ' + yn(r.rows.find((x) => x.title === 'Representable').v),
          want: 'yes, no',
        },
      ],
    ],
    [
      'How many there are, up to isomorphism',
      [
        {
          s: 'Semigroups with 2 and 3 elements: 5 and 24.',
          src: oe('A027851'),
          ...count([['·', 2]], ['(x·y)·z = x·(y·z)'], [2, 3]),
          want: '5, 24',
        },
        {
          s: 'Lattices with 4, 5 and 6 elements: 2, 5 and 15.',
          src: oe('A006966'),
          ...count(
            [
              ['∨', 2],
              ['∧', 2],
            ],
            ['x∨y = y∨x', 'x∧y = y∧x', '(x∨y)∨z = x∨(y∨z)', '(x∧y)∧z = x∧(y∧z)', 'x∨(x∧y) = x', 'x∧(x∨y) = x'],
            [4, 5, 6],
          ),
          want: '2, 5, 15',
        },
        {
          s: 'Closure operators on sets with 2 and 3 points: 5 and 19.',
          src: oe('A193674'),
          ...count([['f', 1]], ['x ≤ f(x)', 'f(f(x)) = f(x)'], [4, 8], { base: 'bool', kind: 'monotone' }),
          want: '5, 19',
        },
      ],
    ],
  ];
}
if (typeof module !== 'undefined') module.exports = published;
