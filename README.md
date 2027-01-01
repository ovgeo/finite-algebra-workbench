# Finite algebra workbench

A calculator for universal algebra and algebraic logic. It works with finite algebras of any signature, runs entirely in the browser, and needs no installation.

**Open it:** https://ovgeo.github.io/finite-algebra-workbench/

## What it does

You enter an algebra 𝔄 by its operation tables, by formulas, from atoms or relations, by axioms, or from a UACalc or Mace4 file, or you pick one of 98 examples. Then you ask about 𝔄 or about V(𝔄), the variety it generates.

- **Structure:** subalgebras, congruences with tame congruence types, commutators, decompositions, homomorphisms, and the extension of given values to a homomorphism.
- **Terms and Maltsev conditions:** Maltsev, majority, Pixley, near-unanimity, edge, Taylor and other terms, congruence distributivity, modularity, semidistributivity and n-permutability.
- **The variety V(𝔄):** subdirectly irreducible members, lattice of subvarieties, free algebras with or without defining relations, congruence extension, amalgamation, surjective epimorphisms and more.
- **The logic of 𝔄:** algebraizability, deduction theorem, Beth properties, interpolation, admissible rules. Classical, modal, intuitionistic, inquisitive, many-valued, two-variable and arrow logics are ready to start from.
- **Theories:** the meaning algebras of the models and the Lindenbaum algebra of a theory, with the lattice of theories above it. In the other direction, axioms for a theory whose Lindenbaum algebra is a given algebra, and translations between consequences and quasi-equations.
- **Boolean algebras with new operations:** you give values, formulas and conditions, such as f(a) = b, x ≤ y ⇒ f(x) ≤ f(y) or “f is a closure operator”. The page finds every way to fill in the rest, or names the conditions that exclude each other. It also says which conditions carry over to V(𝔄).
- **Cylindric and relation algebras:** axioms one by one, representability in dimension 2, set algebras from relations, neat reducts.
- **Reasoning from axioms:** a proof or a finite counterexample for an equation, and algebras given by generators and relations.
- **Search:** all algebras with up to 8 elements, or Boolean algebras with operators with up to 16, that satisfy given equations, if-then conditions and properties, up to isomorphism. You can start from lattices, groups, modal algebras, cylindric algebras and other kinds.

Formulas can be typed in LaTeX, in plain keyboard notation, or with the symbols themselves. Results can be exported to LaTeX, and each has a link that opens the same algebra with the question answered.

## How far to trust it

- "Undecided" means that the computation did not settle the question. It is never a guess.
- Every proof from axioms is checked by a separate program before it is shown. Every counterexample is tested against all axioms.
- The page lists 35 published results, from sizes of free algebras to amalgamation and interpolation, each with its source. One button makes it work them all out again and compare.
- Results were compared with [UACalc](http://www.uacalc.org/) on 61 algebras. There was no disagreement where both gave an answer.
- Some criteria are not quoted from the literature: the test for a deduction term, the number of generators used for structural completeness, the test for the conditional substitution property, and several verdicts for affine varieties, such as those of abelian groups and modules. Their proofs are at the end of the page, under "How the verdicts are reached".

The program has not been peer reviewed. Before you rely on a result in a paper, check it by hand or with another program. If you find a mistake, please report it under "Issues" with the link to the result.

## Running it yourself

Download the folder and open `index.html` in a browser. It makes no requests to other sites, and your algebras stay in your browser.

To run the tests you need [Node.js](https://nodejs.org/) 18 or later:

```
node tests/run-all.js
```

`tests/page.js` tests the page itself in a browser: it uses every button and form and compares the answers with known ones. It needs Chrome and Playwright:

```
npm install --no-save playwright-core
node tests/page.js
```

GitHub runs all these tests on every pull request and on every change to `main`, and publishes the page only when they pass. The results are under [Actions](https://github.com/ovgeo/finite-algebra-workbench/actions/workflows/tests.yml).

| File | Contents |
| --- | --- |
| `engine.js` | algebras, congruences, terms, varieties, logic, examples |
| `eq.js` | prover, proof checker, finite counterexamples, generators and relations |
| `math.js` | notation: letters, indices and powers in the page and in the LaTeX export |
| `glossary.js` | definitions of the terms with a dotted line, with examples and sources, and the box that shows them |
| `core.js` | fast decisions for Boolean algebras with one unary operation |
| `link.js` | links to results |
| `known.js` | published results to compare with |
| `app.js`, `index.html` | the page |
| `tests/` | known counts, results from the literature, comparisons between independent methods, the page in a browser |

## Citing it

GitHub shows a citation under "Cite this repository". Please name the version you used.

## Sources

The list of computations follows R. Freese, E. Kiss and M. Valeriote, *Universal Algebra Calculator*. The main references are H. Andréka, Z. Gyenis, I. Németi and I. Sain, *Universal Algebraic Logic* (2022), and S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra* (Millennium edition). Results on Maltsev varieties follow C. Bergman, *Universal Algebra: Fundamentals and Selected Topics* (2012). The others are listed on the page next to the method that uses them.

## Author and licence

İhsan Övge Öztürk. The program was written with Claude, an AI model by Anthropic.

The code is under the [MIT License](LICENSE). The fonts in `fonts/`, Hanken Grotesk and a part of Noto Sans Math, are under the [SIL Open Font License](fonts/OFL.txt).
