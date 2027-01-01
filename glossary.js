// Definitions: every term that can be tapped on the page, with an example and a source. The marking of the terms is at the end.
const GLOSSARY = (() => {
  const BS = 'Burris and Sankappanavar, A Course in Universal Algebra, ',
    CB = 'C. Bergman, Universal Algebra, ',
    UAL = 'Andréka, Gyenis, Németi and Sain, Universal Algebraic Logic, ',
    STD = 'The usual definition; it has no number in the textbooks used for this page.';
  // key, title, definition, example, source, words in running text that stand for it, 'op' if they do so only where an operation is described
  const L = [
    // algebras
    [
      'variety',
      'Variety',
      'A class of algebras of the same type that is closed under subalgebras, homomorphic images and direct products. Equivalently, the class of all algebras that satisfy some set of equations. V(𝔄) is the smallest variety that contains 𝔄.',
      'All groups form a variety. All finite groups do not, because infinite products of them are infinite.',
      BS + 'II 9.3 and 11.9',
      'variet(?:y|ies)',
    ],
    [
      'subvar',
      'Subvariety',
      'A variety that is contained in a given variety.',
      'Abelian groups form a subvariety of the variety of all groups.',
      BS + 'II 9.3',
      'subvariet(?:y|ies)',
    ],
    [
      'quasivar',
      'Quasivariety',
      'The class of all algebras that satisfy some set of quasi-identities. A quasi-identity is an implication with finitely many equations as premises and one equation as conclusion.',
      'Torsion-free abelian groups satisfy, for each n ≥ 1, the quasi-identity n·x = 0 ⇒ x = 0. They form a quasivariety that is not a variety.',
      BS + 'V 2.24',
      'quasivariet(?:y|ies)|quasi-identit(?:y|ies)|quasi-equations?',
    ],
    [
      'subuniverse',
      'Subuniverse',
      'A set of elements that is closed under all operations and contains all constants. A nonempty subuniverse with the restricted operations is a subalgebra.',
      'The even numbers form a subuniverse of the group of integers.',
      BS + 'II 2.2 and 2.3',
      'subuniverses?|subalgebras?',
    ],
    [
      'generated',
      'Generating set',
      'A set of elements that lies in no proper subuniverse. Every element is then the value of a term at elements of the set.',
      '{1} generates the group ℤ₆, and so does {2, 3}.',
      BS + 'II§3',
      'generating sets?|generators?',
    ],
    [
      'hom',
      'Homomorphism',
      'A map h between algebras of the same type with h(f(x₁,…,xₙ)) = f(h(x₁),…,h(xₙ)) for every operation f.',
      'Sending each integer to its remainder modulo 5 is a homomorphism of rings.',
      BS + 'II 6.1',
      'homomorphisms?',
    ],
    [
      'end',
      'Endomorphism',
      'A homomorphism from an algebra to itself.',
      'x ↦ 2x is an endomorphism of every abelian group.',
      BS + 'II 6.1',
      'endomorphisms?',
    ],
    [
      'aut',
      'Automorphism',
      'A homomorphism from an algebra to itself that is one-to-one and onto. It is proper when it moves at least one element.',
      'The group ℤ₃ has exactly one proper automorphism, x ↦ 2x.',
      BS + 'II 2.1',
      '(?:proper )?automorphisms?',
    ],
    [
      'congruence',
      'Congruence',
      'An equivalence relation θ on an algebra such that, for every operation f, pairs x₁θy₁, …, xₙθyₙ give f(x₁,…,xₙ) θ f(y₁,…,yₙ). Its classes, called blocks, are the elements of the quotient algebra.',
      'On the ring of integers, “has the same remainder modulo 5” is a congruence.',
      BS + 'II 5.1',
      'congruences?',
    ],
    [
      'conlat',
      'Congruence lattice',
      'All congruences of an algebra, ordered by inclusion. The meet of two congruences is their intersection. Their join is the smallest congruence that contains both. The least congruence Δ is equality, and the greatest one ∇ relates all elements.',
      'The congruence lattice of a group is isomorphic to its lattice of normal subgroups.',
      BS + 'II 5.2 and 5.3',
      'congruence lattices?',
    ],
    [
      'princ',
      'Principal congruence',
      'The smallest congruence Cg(x, y) that relates two given elements x and y.',
      'In the ring of integers, Cg(0, 5) is “has the same remainder modulo 5”.',
      BS + 'II 5.5',
      'principal congruences?',
    ],
    [
      'simple',
      'Simple',
      'An algebra is simple when equality Δ and the relation ∇ that relates everything are its only congruences. This page also asks for at least two elements.',
      'The group ℤₙ with n ≥ 2 is simple exactly when n is prime.',
      BS + 'II 8.8',
      'simple',
    ],
    [
      'si',
      'Subdirectly irreducible',
      'An algebra with at least two elements is subdirectly irreducible when it has a least congruence among those different from equality. By Birkhoff’s theorem, every algebra is a subdirect product of subdirectly irreducible ones.',
      'The group ℤₙ with n ≥ 2 is subdirectly irreducible exactly when n is a power of a prime.',
      BS + 'II 8.3, 8.4 and 8.6',
      '(?:finitely many )?subdirectly irreducibles?',
    ],
    [
      'subdir',
      'Subdirect product',
      'A subalgebra of a direct product whose projection to each factor is onto.',
      'The chain with 3 elements is, as a lattice, a subdirect product of two chains with 2 elements.',
      BS + 'II 8.1',
      'subdirect products?|subdirect decompositions?',
    ],
    [
      'indec',
      'Directly indecomposable',
      'An algebra is directly indecomposable when it is not isomorphic to a direct product of two algebras with at least two elements each.',
      'The group ℤ₄ is directly indecomposable. The group ℤ₆ is not, because it is isomorphic to ℤ₂ × ℤ₃.',
      BS + 'II 7.6',
      '(?:directly )?indecomposables?',
    ],
    [
      'free',
      'Free algebra',
      'The free algebra of V(𝔄) on k generators consists of the terms in k variables, where two terms count as equal when they have the same values in 𝔄. It is a quotient of the absolutely free algebra on k generators. Any choice of values for the generators in an algebra of V(𝔄) extends to exactly one homomorphism. {𝔄}, SP(𝔄) and V(𝔄) all have the same free algebras.',
      'The free Boolean algebra on 2 generators has 16 elements.',
      BS + 'II 10.5, 10.9 and 10.10; ' + UAL + '2.5.3 and 2.5.9',
      'free algebras?',
    ],
    [
      'absfree',
      'Absolutely free algebra',
      'The algebra of all terms over a set X of variables, also called the term algebra. Two terms are equal in it only when they are the same expression. An operation f takes the terms t₁, …, tₙ to the term f(t₁,…,tₙ). Every map from X to an algebra of the same type extends to exactly one homomorphism.',
      'Take one binary operation · and X = {x}. In the absolutely free algebra x·(x·x) and (x·x)·x are different elements. In the free semigroup on x they are equal.',
      UAL + '2.4.1 and 2.4.3; ' + BS + 'II 10.4 and 10.8',
      'absolutely free(?: algebras?)?|term algebras?',
    ],
    [
      'relfree',
      'Free algebra with defining relations',
      'Given are an algebra 𝔄, a set X of generators and a set S of equations between terms over X. The algebra consists of the terms over X. Two terms count as equal in it when they have the same value under every map from X to 𝔄 that makes all equations in S true. The equations in S have to hold for the generators, not for all elements. The maps from X to 𝔄 that extend to homomorphisms are exactly those that make S true, and each has only one extension. {𝔄} and SP(𝔄) give the same algebra. V(𝔄) can give a larger one, because in an algebra of V(𝔄) more maps can make S true.',
      'Let 𝔄 be the group D₄ of symmetries of a square, X = {x, y}, and S the equations x·x = y·y and x·y·x = y. For SP(𝔄) the algebra has 4 elements. For V(𝔄) it is the quaternion group Q₈, which has 8 elements and is not in SP(𝔄).',
      UAL + '2.5.10',
      'free algebras? (?:of \\S+ )?with (?:or without )?(?:defining )?relations|defining relations|conditionally free(?: algebras?)?',
    ],
    [
      'term',
      'Term operation',
      'An operation that can be written using only variables and the operations of the algebra.',
      'In a group, x·y⁻¹·z is a term operation.',
      BS + 'II 10.1 and 10.2',
      'term operations?',
    ],
    [
      'poly',
      'Polynomial',
      'An operation that can be written using variables, the operations of the algebra, and fixed elements of the algebra.',
      'In the ring of integers, x·x + 3 is a polynomial, but no term without the constant 1 gives it.',
      BS + 'II 13.3',
      'polynomials?',
    ],
    // congruence conditions
    [
      'cd',
      'Congruence distributive',
      'An algebra is congruence distributive when its congruences satisfy θ ∧ (φ ∨ ψ) = (θ ∧ φ) ∨ (θ ∧ ψ). A variety is congruence distributive when all its members are.',
      'All lattices are congruence distributive. The group ℤ₂ × ℤ₂ is not.',
      BS + 'II 5.8',
      'congruence distributiv(?:e|ity)(?: variet(?:y|ies))?',
    ],
    [
      'cm',
      'Congruence modular',
      'An algebra is congruence modular when its congruences satisfy this law: if θ ⊆ ψ, then θ ∨ (φ ∧ ψ) = (θ ∨ φ) ∧ ψ. A variety is congruence modular when all its members are.',
      'All groups and all lattices are congruence modular. The variety of semilattices is not.',
      BS + 'II 5.8',
      'congruence modular(?:ity|(?: variet(?:y|ies)))?',
    ],
    [
      'cp',
      'Congruence permutable',
      'Two congruences permute when θ∘φ = φ∘θ. Here x (θ∘φ) z means that some y has x θ y and y φ z. An algebra is congruence permutable when all pairs of its congruences permute, and a variety when all its members are.',
      'All groups are congruence permutable. The chain with 3 elements, as a lattice, is not.',
      BS + 'II 5.8',
      'congruence permutab(?:le|ility)|congruences permute',
    ],
    [
      'nperm',
      'n-permutable',
      'Two congruences θ and φ n-permute when θ∘φ∘θ∘… = φ∘θ∘φ∘… with n factors on each side. A variety is n-permutable when all pairs of congruences of its members n-permute.',
      '2-permutable means permutable. Implication algebras are 3-permutable but not 2-permutable.',
      STD,
      '(?:n|\\d+)-permutable(?: for some n)?|n-permute',
    ],
    [
      'arith',
      'Arithmetical',
      'A variety is arithmetical when it is both congruence distributive and congruence permutable. For a variety this is the same as having a Pixley term.',
      'Boolean algebras and Heyting algebras form arithmetical varieties. Lattices and groups do not.',
      BS + 'II 12.4 and 12.5',
      'arithmetical(?: variet(?:y|ies))?',
    ],
    [
      'sd',
      'Semidistributive',
      'A lattice is meet-semidistributive, SD(∧), when x ∧ y = x ∧ z implies x ∧ y = x ∧ (y ∨ z). It is join-semidistributive, SD(∨), when the same holds with ∧ and ∨ exchanged. A variety is congruence meet-semidistributive when all congruence lattices of its members satisfy SD(∧).',
      'The variety of semilattices is congruence meet-semidistributive, but not congruence modular.',
      STD,
      '(?:congruence )?(?:meet-|join-)?semidistributiv(?:e|ity)',
    ],
    [
      'cep',
      'Congruence extension property (CEP)',
      'An algebra 𝔄 has the CEP when every congruence of a subalgebra 𝔅 is the restriction of a congruence of 𝔄 to 𝔅. A variety has the CEP when all its members do.',
      'All abelian groups have it. The alternating group on 5 letters does not: it is simple, but it has subgroups that are not.',
      CB + '5.14',
      'congruence extension(?: property)?|CEP',
    ],
    [
      'uniform',
      'Uniform congruences',
      'An algebra is congruence uniform when, for each congruence, all blocks have the same number of elements.',
      'All groups are congruence uniform. The chain with 3 elements, as a lattice, is not.',
      BS + 'IV 13.3',
      'congruence[ -]uniform',
    ],
    [
      'regular',
      'Regular congruences',
      'An algebra is congruence regular when no two different congruences have a block in common.',
      'All groups are congruence regular: the block of the identity determines the congruence.',
      CB + 'exercises to §7.2',
      'congruence[ -]regular',
    ],
    [
      'finv',
      'Fully invariant congruence',
      'A congruence θ with h(x) θ h(y) for all pairs x θ y and all endomorphisms h.',
      'In a group, the congruence given by the commutator subgroup is fully invariant.',
      BS + 'II 14.1',
      'fully invariant(?: congruences?)?',
    ],
    [
      'types',
      'Tame congruence types',
      'Tame congruence theory gives each pair of neighbouring congruences of a finite algebra one of five types. The type says which operations polynomials can produce on certain small subsets: 1 only unary ones, 2 those of a vector space, 3 all Boolean operations, 4 those of a two-element lattice, 5 those of a two-element semilattice.',
      'A nontrivial finite Boolean algebra has only type 3. A nontrivial finite abelian group has only type 2.',
      CB + 'chapter 8',
      '(?:tame congruence )?types(?= omitted| never|:|$)|tame congruence types',
    ],
    // commutator
    [
      'comm',
      'Commutator [α, β]',
      'A congruence α centralizes a congruence β modulo a congruence δ when, for every term t, all pairs x α y and all tuples u, v of β-related elements, t(x,u) δ t(x,v) implies t(y,u) δ t(y,v). The commutator [α, β] is the smallest such δ.',
      'In a group, the commutator of two congruences comes from the commutator [M, N] of the two normal subgroups.',
      CB + '7.42',
      'commutators?',
    ],
    [
      'center',
      'Center',
      'The congruence that relates x and y when, for every term t and all tuples u and v, t(x,u) = t(x,v) holds exactly when t(y,u) = t(y,v) holds.',
      'In a group, two elements are related exactly when they lie in the same coset of the usual center.',
      BS + 'II 13.1',
      'center',
    ],
    [
      'abelian',
      'Abelian',
      'An algebra is abelian when every term t satisfies: if t(x,u) = t(x,v), then t(y,u) = t(y,v), for all elements x, y and all tuples u, v. Equivalently, [∇, ∇] is equality.',
      'A group is abelian in this sense exactly when it is commutative. All modules are abelian. A lattice with at least 2 elements is not.',
      CB + 'definition 7.23',
      'abelian(?! group)',
    ],
    [
      'affine',
      'Affine',
      'An algebra is affine when it has the same polynomials as a module over some ring. By a theorem of Herrmann, in a congruence modular variety the affine algebras are exactly the abelian ones.',
      'All abelian groups and all vector spaces are affine.',
      BS + 'II§13',
      'affine',
    ],
    [
      'nilpotent',
      'Nilpotent',
      'Start with ∇ and take the commutator with ∇ again and again: [∇, ∇], then [∇, [∇, ∇]], and so on. The algebra is nilpotent when this reaches equality, and its class is the number of steps.',
      'The group of symmetries of a square is nilpotent of class 2. The symmetric group on 3 letters is not nilpotent.',
      STD,
      'nilpotent',
    ],
    [
      'solvable',
      'Solvable',
      'Start with θ₀ = ∇ and put θₖ₊₁ = [θₖ, θₖ]. The algebra is solvable when some θₖ is equality, and its length is the least such k.',
      'The symmetric group on 3 letters is solvable of length 2. The alternating group on 5 letters is not solvable.',
      CB + '§8.2',
      'solvable',
    ],
    // properties of varieties
    [
      'semisimple',
      'Semisimple variety',
      'A variety is semisimple when all its subdirectly irreducible members are simple.',
      'The variety of Boolean algebras is semisimple. The variety of all groups is not, because of ℤ₄.',
      CB + '5.15',
      'semisimpl(?:e|icity)',
    ],
    [
      'directrep',
      'Directly representable',
      'A variety is directly representable when it is generated by a finite algebra and has, up to isomorphism, only finitely many finite members that are directly indecomposable. Every finite member is then a product of algebras from a finite list.',
      'The variety of Boolean algebras: every finite member is a power of the one with 2 elements.',
      BS + 'IV 13.1',
      'directly representable',
    ],
    [
      'discrim',
      'Discriminator variety',
      'The discriminator on a set is t(x,y,z) = z if x = y, and t(x,y,z) = x if x ≠ y. A variety is a discriminator variety when it is generated by a class of algebras on which one common term gives the discriminator.',
      'Boolean algebras, with the term (x ∧ ¬y) ∨ (x ∧ z) ∨ (¬x ∧ ¬y ∧ z) on the one with 2 elements.',
      BS + 'IV 9.1 and 9.3',
      'discriminator variet(?:y|ies)|(?:the )?discriminator(?: terms?)?',
    ],
    [
      'fh',
      'Fraser–Horn property',
      'A variety has the Fraser–Horn property when every congruence of a product 𝔅 × ℭ of two members has the form θ × φ, with θ a congruence of 𝔅 and φ a congruence of ℭ.',
      'All congruence distributive varieties have it. Abelian groups do not: ℤ₂ × ℤ₂ has a congruence that is not such a product.',
      STD,
      'Fraser–Horn(?: property)?',
    ],
    [
      'dpc',
      'Definable principal congruences (DPC)',
      'A variety has definable principal congruences when one first-order formula Φ(x,y,z,w) says, in every member, that the pair (x, y) lies in Cg(z, w).',
      'Commutative rings with identity: (x, y) lies in Cg(z, w) exactly when x − y = r·(z − w) for some r.',
      BS + 'V 3.4',
      'definable principal congruences|DPC',
    ],
    [
      'edpc',
      'Equationally definable principal congruences (EDPC)',
      'A variety has EDPC when there are finitely many equations in x, y, z, w that hold together exactly when the pair (x, y) lies in Cg(z, w), in every member.',
      'Heyting algebras: (x, y) lies in Cg(z, w) exactly when (z ↔ w) ∧ x = (z ↔ w) ∧ y.',
      STD,
      'equationally definable principal congruences|EDPC',
    ],
    [
      'ap',
      'Amalgamation property (AP)',
      'A class of algebras has the AP when, for any two members 𝔅 and ℭ with a common subalgebra 𝔇 in the class, some member contains copies of 𝔅 and ℭ in which the elements of 𝔇 coincide.',
      'Groups, distributive lattices and Boolean algebras have it. Semigroups do not.',
      UAL + '4.4.17',
      'amalgamation(?: property)?(?= |$)|AP',
    ],
    [
      'sap',
      'Strong amalgamation property',
      'The amalgamation property with the extra condition that the copies of 𝔅 and ℭ can always be chosen to have only the elements of 𝔇 in common.',
      'Groups and Boolean algebras have it. Distributive lattices have only the plain amalgamation property.',
      STD,
      'strong amalgamation(?: property)?',
    ],
    [
      'es',
      'Surjective epimorphisms (ES)',
      'A homomorphism h is an epimorphism of a class of algebras when any two different homomorphisms f and g into a member satisfy f∘h ≠ g∘h. The class has surjective epimorphisms when all its epimorphisms are onto.',
      'Groups and Boolean algebras have the property. Rings do not: the inclusion of the integers in the rational numbers is an epimorphism.',
      UAL + '2.3.3',
      'surjective epimorphisms|epimorphisms(?: in \\S+)? are onto|epimorphisms?',
    ],
    [
      'epic',
      'Epic subalgebra',
      'A subalgebra 𝔅 of ℭ is epic when any two homomorphisms from ℭ to a member of the class that agree on 𝔅 are equal. It is a proper epic subalgebra when it is also different from ℭ.',
      'In the bounded distributive lattice with 4 elements 0, p, q, 1, where p and q are complements, {0, p, 1} is epic: the value of p determines the value of its complement.',
      UAL + '2.3.3',
      '(?:proper )?epic(?: subalgebras?)?',
    ],
    [
      'ti',
      'Transferable injections',
      'A variety has transferable injections when, for every embedding 𝔅 → ℭ and every homomorphism 𝔅 → 𝔇 between members, there are a member 𝔈, an embedding 𝔇 → 𝔈 and a homomorphism ℭ → 𝔈 such that both ways from 𝔅 to 𝔈 agree. For varieties this is the same as having both the CEP and the AP.',
      'Abelian groups and Boolean algebras have the property. The variety of all groups does not, because it lacks the CEP.',
      STD,
      'transferable injections',
    ],
    [
      'minimal',
      'Minimal (equationally complete)',
      'A variety with a member of at least two elements is minimal when its only proper subvariety is the class of one-element algebras.',
      'The variety of distributive lattices, and the variety of abelian groups with p·x = 0 for a prime p.',
      BS + 'II 14.20',
      'minimal(?: \\(equationally complete\\)| variet(?:y|ies))|equationally complete',
    ],
    [
      'finbased',
      'Finitely based',
      'An algebra or a variety is finitely based when all its equations follow from finitely many of them.',
      'Every finite group is finitely based (Oates and Powell), but some finite semigroups are not (Perkins).',
      BS + 'V 4.1',
      'finitely based',
    ],
    [
      'qcrit',
      'Quasicritical',
      'A finite algebra is quasicritical when it does not belong to the quasivariety generated by its proper subalgebras.',
      'The group ℤ₄ is quasicritical. The group ℤ₂ × ℤ₂ is not.',
      STD,
      'quasicritical',
    ],
    // primality
    [
      'hersimple',
      'Hereditarily simple',
      'An algebra is hereditarily simple when each of its subalgebras is simple or has only one element.',
      'Every finite field, as a ring.',
      BS + 'IV 10.5',
      'hereditarily simple',
    ],
    [
      'quasiprimal',
      'Quasiprimal',
      'A finite algebra is quasiprimal when the discriminator, t(x,y,z) = z if x = y and x otherwise, is one of its term operations.',
      'Every finite field, as a ring.',
      BS + 'IV 10.6 and 10.7',
      'quasiprimal(?:: has a discriminator term)?',
    ],
    [
      'switch',
      'Switching term between constants',
      'For two constants u and w, a unary term c(x) with c(u) = u and c(x) = w for all x ≠ u. In 𝔄 it says by an equation whether x equals u.',
      'In the modal algebras of S5 with a single cluster, □x is 1 for x = 1 and 0 for all other x.',
      UAL + '§2.7',
      'switching terms?(?: between constants)?',
    ],
    [
      'demisemi',
      'Demi-semi-primal',
      'A quasiprimal algebra is demi-semi-primal when every isomorphism between subalgebras with at least two elements extends to an automorphism of the whole algebra.',
      'The field with 4 elements, as a ring with identity.',
      BS + 'IV§10, exercise 5',
      'demi-semi-primal',
    ],
    [
      'semiprimal',
      'Semiprimal',
      'A quasiprimal algebra is semiprimal when no two different subalgebras with at least two elements are isomorphic, and no subalgebra has a proper automorphism. For a finite algebra this means: every operation that preserves all subalgebras is a term operation.',
      'The Łukasiewicz chain with values 0, ½, 1.',
      BS + 'IV§10, exercise 6',
      'semiprimal',
    ],
    [
      'primal',
      'Primal',
      'A finite algebra is primal when every operation on its elements with at least one argument is a term operation.',
      'The Boolean algebra with 2 elements, and the field ℤₚ as a ring with identity, for p prime.',
      BS + 'IV 7.2',
      'primal(?:ity)?',
    ],
    [
      'funcomp',
      'Functionally complete',
      'A finite algebra is functionally complete when every operation on its elements is a polynomial: it can be written using variables, the operations and fixed elements.',
      'Every finite field, as a ring, and every finite simple group that is not commutative.',
      BS + 'IV 11.1',
      'functionally complete',
    ],
    // terms
    [
      'maltsev',
      'Maltsev term',
      'A term t with t(x,y,y) = x and t(x,x,y) = y. A variety has one exactly when it is congruence permutable.',
      'In groups, t(x,y,z) = x·y⁻¹·z.',
      BS + 'II 12.2 and 12.8',
      'maltsev(?: terms?| operations?)?',
    ],
    [
      'majority',
      'Majority term',
      'A term t with t(x,x,y) = t(x,y,x) = t(y,x,x) = x. A variety that has one is congruence distributive.',
      'In lattices, t(x,y,z) = (x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x).',
      BS + 'II 12.3 and 12.8',
      'majority(?: terms?| operations?)?',
    ],
    [
      'minority',
      'Minority term',
      'A term t with t(x,y,y) = t(y,x,y) = t(y,y,x) = x.',
      'In abelian groups with x + x = 0, t(x,y,z) = x + y + z.',
      STD,
      'minority(?: terms?)?',
    ],
    [
      'pixley',
      'Pixley term',
      'A term t with t(x,y,y) = t(x,y,x) = x and t(x,x,y) = y. A variety has one exactly when it is arithmetical. It is also called a 2/3-minority term.',
      'In Boolean algebras, t(x,y,z) = (x ∧ ¬y) ∨ (x ∧ z) ∨ (¬x ∧ ¬y ∧ z).',
      BS + 'II 12.5 and 12.8',
      'pixley(?: terms?| operations?)?',
    ],
    [
      'nu',
      'Near-unanimity term',
      'A term t with at least 3 arguments that has value x whenever at most one of its arguments differs from x. With 3 arguments it is a majority term.',
      'In lattices, every majority term.',
      STD,
      'near-unanimity(?: terms?)?',
    ],
    [
      'wnu',
      'Weak near-unanimity term',
      'A term t with at least 2 arguments, t(x,x,…,x) = x, and t(y,x,…,x) = t(x,y,x,…,x) = … = t(x,…,x,y).',
      'In semilattices, x₁·x₂·…·xₖ.',
      STD,
      '(?:quasi )?weak near-unanimity(?: terms?)?',
    ],
    [
      'edge',
      'Edge term',
      'A k-edge term is a term t with k + 1 arguments that satisfies t(y,y,x,…,x) = x, t(y,x,y,x,…,x) = x, and, for each argument from the fourth to the last, t = x when that argument is y and all others are x.',
      'For k = 2 the equations are t(y,y,x) = x and t(y,x,y) = x. In groups, t(x,y,z) = y·x⁻¹·z does this.',
      STD,
      '(?:k|\\d+)-edge(?: terms?)?|edge terms?',
    ],
    [
      'cyclic',
      'Cyclic term',
      'A term t with t(x,…,x) = x and t(x₁,x₂,…,xₖ) = t(x₂,…,xₖ,x₁).',
      'In semilattices, x·y. In the group ℤ₃, 2x + 2y.',
      STD,
      'cyclic(?: terms?)',
    ],
    [
      'taylor',
      'Taylor term',
      'A term t with t(x,…,x) = x that satisfies, for each argument position, an equation between two uses of t in which that position holds the variable x on the left and y on the right.',
      'Every binary term with t(x,x) = x and t(x,y) = t(y,x). Every Maltsev or majority term is a Taylor term too.',
      CB + '8.53',
      'taylor(?: terms?)?',
    ],
    [
      'difference',
      'Difference term',
      'A term t with t(x,x,y) = y, and with t(x,y,y) related to x by the commutator [θ, θ], where θ = Cg(x, y).',
      'Every congruence modular variety has one. In groups, t(x,y,z) = x·y⁻¹·z.',
      STD,
      'difference terms?',
    ],
    [
      'jonsson',
      'Jónsson terms',
      'Terms d₀, …, dₙ with d₀(x,y,z) = x, dₙ(x,y,z) = z, dᵢ(x,y,x) = x for all i, dᵢ(x,x,y) = dᵢ₊₁(x,x,y) for even i, and dᵢ(x,y,y) = dᵢ₊₁(x,y,y) for odd i. A variety has such terms exactly when it is congruence distributive.',
      'In lattices: x, then a majority term, then z.',
      BS + 'II 12.6',
      'jónsson terms?',
    ],
    [
      'gumm',
      'Gumm terms',
      'Terms d₀, …, dₙ and p with d₀(x,y,z) = x, dᵢ(x,y,x) = x for all i, dᵢ(x,y,y) = dᵢ₊₁(x,y,y) for even i, dᵢ(x,x,y) = dᵢ₊₁(x,x,y) for odd i, dₙ(x,y,y) = p(x,y,y) and p(x,x,y) = y. A variety has such terms exactly when it is congruence modular.',
      'In groups: d₀ = x alone, with p = x·y⁻¹·z.',
      STD,
      'gumm terms?',
    ],
    // lattices
    [
      'lattice',
      'Lattice',
      'A set with two operations ∨ and ∧ that are commutative, associative and idempotent, and satisfy x ∧ (x ∨ y) = x and x ∨ (x ∧ y) = x. Then x ≤ y means x ∧ y = x, and x ∨ y and x ∧ y are the least upper bound and the greatest lower bound of x and y.',
      'The subsets of a set, with union and intersection.',
      BS + 'I 1.1',
      'lattice',
      'op',
    ],
    [
      'dlat',
      'Distributive lattice',
      'A lattice with x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z). Equivalently, neither M₃ nor N₅ is isomorphic to a sublattice of it.',
      'Every chain, and the subsets of a set.',
      BS + 'I 3.1 and 3.6',
      'distributive lattices?',
    ],
    [
      'mlat',
      'Modular lattice',
      'A lattice in which x ≤ y implies x ∨ (z ∧ y) = (x ∨ z) ∧ y. Equivalently, the lattice N₅ is not isomorphic to a sublattice of it.',
      'The normal subgroups of any group, and the subspaces of any vector space.',
      BS + 'I 3.3 and 3.5',
      '(?:non-)?modular lattices?',
    ],
    [
      'usm',
      'Upper semimodular',
      'One element covers another when it is greater and no element lies strictly between them. A finite lattice is upper semimodular when x ∨ y covers both x and y whenever x and y are different and both cover the same element.',
      'The lattice of all partitions of a finite set.',
      STD,
      '(?:upper )?semimodular',
    ],
    [
      'compl',
      'Complemented lattice',
      'A lattice with least element 0 and greatest element 1 in which every element x has a complement: an element y with x ∨ y = 1 and x ∧ y = 0.',
      'The subsets of a set. A chain with more than 2 elements is not complemented.',
      CB + '2.11',
      '(?<!relatively |pseudo)complemented(?: lattices?)?',
    ],
    [
      'relcompl',
      'Relatively complemented lattice',
      'A lattice in which, for all x ≤ y ≤ z, some element w satisfies y ∨ w = z and y ∧ w = x.',
      'The subspaces of a vector space.',
      BS + 'IV 8.6',
      'relatively complemented',
    ],
    [
      'atomistic',
      'Atomistic',
      'An atom is an element that covers the least element 0: it is greater than 0 with nothing strictly between. A finite lattice is atomistic when every element is a join of atoms.',
      'The subsets of a finite set: the atoms are the sets with one element.',
      STD,
      'atomistic',
    ],
    [
      'atom',
      'Atom',
      'An element that is greater than the least element 0, with no element strictly between.',
      'In the subsets of a set, the sets with one element.',
      STD,
      'atoms?',
      'op',
    ],
    [
      'selfdual',
      'Self-dual lattice',
      'A lattice that is isomorphic to the one obtained by turning its order upside down.',
      'Every finite chain, and M₃ and N₅.',
      STD,
      'self-dual',
    ],
    [
      'irred',
      'Join irreducible and meet irreducible',
      'In a finite lattice, an element is join irreducible when it covers exactly one element, and meet irreducible when exactly one element covers it.',
      'In a finite chain, every element but the least is join irreducible.',
      CB + '3.21 for meet irreducible',
      '(?:completely )?(?:join|meet) irreducibles?',
    ],
    [
      'lengthwidth',
      'Length and width',
      'The length of a finite lattice is one less than the number of elements of its longest chain. Its width is the largest number of elements of which no two are comparable.',
      'The subsets of a set with 3 elements have length 3 and width 3.',
      STD,
      'length(?= \\d+, width)',
    ],
    // kinds of operations
    [
      'commutative',
      'Commutative',
      'A binary operation is commutative when x·y = y·x for all x and y.',
      'Addition of numbers. Multiplication of 2 × 2 matrices is not commutative.',
      STD,
      'commutative(?= *(?:$|[,;.]|loop|ring))',
      'op',
    ],
    [
      'associative',
      'Associative',
      'A binary operation is associative when (x·y)·z = x·(y·z) for all x, y and z.',
      'Addition of numbers. Subtraction is not associative.',
      STD,
      'associative',
    ],
    [
      'idempotent',
      'Idempotent',
      'A binary operation is idempotent when x·x = x for all x. An operation f with more arguments is idempotent when f(x,…,x) = x.',
      'The maximum of two numbers.',
      BS + 'III 3.5',
      'idempotent',
    ],
    [
      'alternative',
      'Alternative',
      'A binary operation is alternative when (x·x)·y = x·(x·y) and y·(x·x) = (y·x)·x for all x and y.',
      'Multiplication of octonions. It is not associative.',
      STD,
      'alternative',
      'op',
    ],
    [
      'flexible',
      'Flexible',
      'A binary operation is flexible when (x·y)·x = x·(y·x) for all x and y.',
      'Every commutative operation.',
      STD,
      'flexible',
      'op',
    ],
    [
      'medial',
      'Medial',
      'A binary operation is medial, or entropic, when (x·y)·(z·w) = (x·z)·(y·w) for all x, y, z and w.',
      'The mean (x + y) / 2 of two numbers.',
      CB + '§4.2',
      'medial',
      'op',
    ],
    [
      'selfdist',
      'Left self-distributive',
      'A binary operation is left self-distributive when x·(y·z) = (x·y)·(x·z) for all x, y and z.',
      'In a group, the operation that sends (x, y) to x·y·x⁻¹.',
      STD,
      'left self-distributive',
      'op',
    ],
    [
      'involution',
      'Involution',
      'A unary operation f with f(f(x)) = x for all x. It reverses a binary operation · when f(x·y) = f(y)·f(x).',
      'The inverse in a group.',
      STD,
      'involutions?',
      'op',
    ],
    [
      'identity',
      'Identity element',
      'An element e with e·x = x·e = x for all x.',
      '1 for multiplication, and 0 for addition.',
      STD,
      '(?:with(?:out)? )?identity(?= |$|[.,;])',
      'op',
    ],
    ['zero', 'Zero element', 'An element z with z·x = x·z = z for all x.', '0 for multiplication.', STD, 'zero', 'op'],
    [
      'groupoid',
      'Groupoid',
      'A set with one binary operation, with no law assumed.',
      'The numbers with subtraction.',
      BS + 'II§1',
      'groupoid',
      'op',
    ],
    [
      'semigroup',
      'Semigroup',
      'A set with one associative binary operation. With an identity element it is called a monoid.',
      'All maps from a set to itself, with composition.',
      CB + '1.3',
      'semigroups?',
    ],
    ['band', 'Band', 'A semigroup with x·x = x for all x.', 'Any set with x·y = x.', STD, 'band', 'op'],
    [
      'semilattice',
      'Semilattice',
      'A set with one binary operation that is commutative, associative and idempotent. Putting x ≤ y when x·y = x gives a partial order.',
      'The subsets of a set, with intersection.',
      BS + 'II§1',
      'semilattices?(?: terms?)?',
    ],
    [
      'group',
      'Group',
      'A set with an associative binary operation, an identity element e, and for each x an inverse x⁻¹ with x·x⁻¹ = x⁻¹·x = e. On a finite set it is enough that the operation is associative and each row and each column of its table contains every element once.',
      'The symmetries of a square.',
      CB + '1.4',
      '(?<!abelian )group(?!oid|s)',
      'op',
    ],
    [
      'abgroup',
      'Abelian group',
      'A group whose operation is commutative.',
      'The numbers 0 to 5 with addition modulo 6.',
      CB + '1.4',
      'abelian groups?',
    ],
    [
      'quasigroup',
      'Quasigroup',
      'A set with a binary operation such that, for all x and y, the equations x·u = y and v·x = y each have exactly one solution. For a finite set: each row and each column of the table contains every element once.',
      'The integers with subtraction.',
      CB + '1.6',
      '(?<!Steiner )quasigroups?',
    ],
    [
      'loop',
      'Loop',
      'A quasigroup with an identity element.',
      'Every group. The octonions different from 0, with multiplication, form a loop that is not a group.',
      BS + 'II§1',
      'loops?',
      'op',
    ],
    [
      'steiner',
      'Steiner quasigroup',
      'A set with a binary operation that satisfies x·x = x, x·y = y·x and x·(x·y) = y.',
      'The numbers 0, 1, 2 with x·y = 2x + 2y modulo 3.',
      BS + 'III 1.3',
      'Steiner quasigroups?',
    ],
    [
      'quandle',
      'Quandle',
      'A set with a binary operation such that x·x = x, (x·y)·z = (x·z)·(y·z), and for each y the map x ↦ x·y is one-to-one and onto.',
      'A group, with the operation that sends (x, y) to y⁻¹xy.',
      STD,
      'quandles?',
      'op',
    ],
    [
      'boolean',
      'Boolean algebra',
      'A distributive lattice with a least element 0, a greatest element 1 and a unary operation ¬ such that x ∨ ¬x = 1 and x ∧ ¬x = 0.',
      'The subsets of a set, with union, intersection and complement.',
      BS + 'IV 1.1',
      'Boolean algebras?(?! with)|Boolean complement',
    ],
    [
      'mv',
      'MV-algebra',
      'A set with a commutative and associative operation ⊕, an element 0 with x ⊕ 0 = x, and a unary operation ¬ such that ¬¬x = x, x ⊕ ¬0 = ¬0 and ¬(¬x ⊕ y) ⊕ y = ¬(¬y ⊕ x) ⊕ x. These are the algebras of Łukasiewicz logic.',
      'The numbers from 0 to 1 with x ⊕ y = min(1, x + y) and ¬x = 1 − x.',
      STD,
      'MV-algebras?',
    ],
    [
      'hilbertalg',
      'Hilbert algebra',
      'A set with → and an element 1 such that x → (y → x) = 1, (x → (y → z)) → ((x → y) → (x → z)) = 1, and x → y = y → x = 1 only when x = y. These are the algebras of the implication of intuitionistic logic.',
      'The implication of any Heyting algebra.',
      STD,
      'Hilbert algebras?(?: \\(positive implication\\))?',
    ],
    [
      'implalg',
      'Implication algebra',
      'A Hilbert algebra that also satisfies (x → y) → x = x. These are the algebras of the implication of classical logic.',
      'The implication ¬x ∨ y of any Boolean algebra.',
      STD,
      'implication algebras?(?: \\(classical →\\))?',
    ],
    [
      'heyting',
      'Relative pseudocomplement (Heyting implication)',
      'In a lattice, x → y is the greatest z with x ∧ z ≤ y. A lattice with least element 0 in which x → y always exists is a Heyting algebra.',
      'In a finite chain, x → y is the greatest element when x ≤ y, and y otherwise.',
      BS + 'II§1',
      'relative pseudocomplement(?:, a Heyting implication)?|Heyting (?:algebras?|implication)',
    ],
    [
      'pseudo',
      'Pseudocomplement',
      'In a lattice with least element 0, the pseudocomplement of x is the greatest y with x ∧ y = 0.',
      'In a finite chain, the pseudocomplement of 0 is the greatest element, and that of every other element is 0.',
      CB + '3.32',
      '(?<!relative )pseudocomplement',
    ],
    [
      'stone',
      'Stone identity',
      'The equation x* ∨ x** = 1, where x* is the pseudocomplement of x.',
      'It holds in every chain with a least and a greatest element.',
      CB + '§3.5',
      'Stone identity',
    ],
    [
      'demorgan',
      'De Morgan negation',
      'A unary operation ¬ on a distributive lattice with ¬¬x = x, ¬(x ∨ y) = ¬x ∧ ¬y and ¬(x ∧ y) = ¬x ∨ ¬y.',
      'The numbers from 0 to 1 with maximum, minimum and ¬x = 1 − x.',
      STD,
      'De Morgan negation',
    ],
    [
      'kleene',
      'Kleene algebra',
      'A distributive lattice with a De Morgan negation that satisfies x ∧ ¬x ≤ y ∨ ¬y for all x and y.',
      'The chain 0, ½, 1 with ¬x = 1 − x.',
      STD,
      'Kleene algebras?',
    ],
    [
      'ortho',
      'Orthocomplement',
      'A unary operation ′ on a lattice with least element 0 and greatest element 1 such that x″ = x, x ∨ x′ = 1, x ∧ x′ = 0, (x ∨ y)′ = x′ ∧ y′ and (x ∧ y)′ = x′ ∨ y′.',
      'The orthogonal complement of the subspaces of the plane.',
      BS + 'II§1',
      'orthocomplement',
    ],
    [
      'oml',
      'Orthomodular lattice',
      'A lattice with an orthocomplement ′ in which x ≤ y implies x ∨ (x′ ∧ y) = y.',
      'The closed subspaces of a Hilbert space.',
      BS + 'II§1',
      'orthomodular lattices?',
    ],
    [
      'polarity',
      'Polarity',
      'A unary operation f on a lattice with f(f(x)) = x, f(x ∨ y) = f(x) ∧ f(y) and f(x ∧ y) = f(x) ∨ f(y).',
      'The orthogonal complement of the subspaces of the plane.',
      STD,
      'polarity',
      'op',
    ],
    [
      'normal',
      'Normal operator',
      'An operation f on a lattice with least element 0 is normal when its value is 0 as soon as one argument is 0. For a unary operation this means f(0) = 0.',
      'The modal operator ◇: “possibly false” is false.',
      UAL + '§2.8',
      'normal',
      'op',
    ],
    [
      'additive',
      'Additive operator',
      'A unary operation f on a lattice is additive when f(x ∨ y) = f(x) ∨ f(y). An operation with more arguments is additive when this holds in each argument.',
      'The modal operator ◇: “possibly p or q” means “possibly p, or possibly q”.',
      UAL + '§2.8',
      'additive',
      'op',
    ],
    [
      'monotone',
      'Monotone operation',
      'A unary operation f on an ordered set is monotone when x ≤ y implies f(x) ≤ f(y).',
      'Every additive operator.',
      STD,
      'monotone',
      'op',
    ],
    [
      'closure',
      'Closure operator',
      'A unary operation f on an ordered set such that x ≤ f(x), f(f(x)) = f(x), and x ≤ y implies f(x) ≤ f(y).',
      'The closure of a set in a topological space.',
      BS + 'I 5.1',
      'closure operators?',
    ],
    [
      'interior',
      'Interior operator',
      'A unary operation f on an ordered set such that f(x) ≤ x, f(f(x)) = f(x), and x ≤ y implies f(x) ≤ f(y).',
      'The interior of a set in a topological space.',
      STD,
      'interior operators?',
    ],
    [
      'k4',
      'K4 axioms',
      'The operator ◇ is normal and additive, and ◇◇x ≤ ◇x. For worlds this means that the relation “sees” is transitive.',
      'In time: “later than later” is later.',
      STD,
      'K4 axioms(?: hold)?',
    ],
    [
      's4',
      'S4 axioms',
      'The operator ◇ is normal and additive, x ≤ ◇x and ◇◇x ≤ ◇x. For worlds this means that the relation “sees” is reflexive and transitive.',
      'The closure operator of a topological space.',
      STD,
      'S4 axioms(?: hold)?',
    ],
    [
      's5',
      'S5 axioms',
      'The S4 axioms together with x ≤ ¬◇¬◇x. For worlds this means that the relation “sees” is an equivalence relation.',
      '◇x = 1 for all x ≠ 0, and ◇0 = 0.',
      STD,
      'S5 axioms(?: hold)?',
    ],
    [
      'kb',
      'KB axioms',
      'The operator ◇ is normal and additive, and x ≤ ¬◇¬◇x. For worlds this means that the relation “sees” is symmetric.',
      'Worlds are the points of a graph, and each point sees its neighbours.',
      STD,
      'KB axioms(?: hold)?',
    ],
    [
      'gl',
      'GL axioms',
      'The operator ◇ is normal and additive, and ◇x = ◇(x ∧ ¬◇x). On finitely many worlds this means that the relation “sees” is transitive and no world sees itself.',
      'In arithmetic, ◇ read as “is consistent with the axioms” (Solovay).',
      STD,
      'GL axioms(?: hold)?',
    ],
    [
      'residual',
      'Residual',
      'A binary operation → is the residual of · on an ordered set when x·y ≤ z holds exactly when y ≤ x → z.',
      'In a Heyting algebra, → is the residual of ∧.',
      STD,
      'residual',
      'op',
    ],
    [
      'ring',
      'Ring',
      'A set with + and · such that + is the operation of an abelian group, · is associative, and x·(y + z) = x·y + x·z and (x + y)·z = x·z + y·z. It is called nonassociative when associativity of · is not assumed.',
      'The integers, and the 2 × 2 matrices of integers.',
      BS + 'II§1',
      '(?:nonassociative |division )?ring(?!s)',
      'op',
    ],
    [
      'field',
      'Field',
      'A ring with commutative multiplication and an identity element 1 ≠ 0 in which every element different from 0 has an inverse for multiplication.',
      'The rational numbers, and the numbers 0 to p − 1 modulo a prime p.',
      STD,
      'field',
      'op',
    ],
    [
      'boolring',
      'Boolean ring',
      'A ring with x·x = x for all x. Then x·y = y·x and x + x = 0 hold as well.',
      'The subsets of a set, with symmetric difference as + and intersection as ·.',
      BS + 'IV 2.1',
      'Boolean rings?',
    ],
    // logic
    [
      'valid',
      'Valid',
      'A formula is valid when it takes a designated value in every model, that is, for all values of its variables in 𝔄. Γ ⊨ φ means that φ has a designated value in every model in which all formulas of Γ have one.',
      'In classical logic, p ∨ ¬p is valid.',
      UAL + '3.1.5',
      '(?:is |are )?valid(?: formulas?)?',
    ],
    [
      'filterprop',
      'Filter property (algebraizable)',
      'A logic has the filter property when two things can be expressed. First, there are formulas Δᵢ(x,y) that are all true in a model exactly when x and y have the same value there. Second, there are pairs of unary terms εⱼ, δⱼ such that x is true in a model exactly when all the equations εⱼ(x) = δⱼ(x) hold there. For the logic of a finite algebra 𝔄, this is what makes it algebraizable.',
      'Classical logic, with x Δ y = x ↔ y, ε(x) = x and δ(x) = 1.',
      UAL + '3.3.18 and 3.4.1',
      'filter property(?: \\(algebraizable\\))?|algebraizab(?:le|ility)',
    ],
    [
      'compact',
      'Compact',
      'A logic is compact when Γ ⊨ φ always implies Γ₀ ⊨ φ for some finite part Γ₀ of Γ.',
      'Classical propositional logic.',
      UAL + '4.1.1',
      'compact(?:ness)?',
    ],
    [
      'decidable',
      'Decidable',
      'A logic is decidable when some algorithm tells, for every formula, whether it is valid.',
      'Classical propositional logic, by truth tables. Classical first-order logic is not decidable.',
      UAL + '4.5.1',
      'decidab(?:le|ility)',
    ],
    [
      'hilbert',
      'Hilbert system, completeness and soundness',
      'A Hilbert system consists of finitely many axiom schemes and finitely many rules, and Γ ⊢ φ means that φ can be derived from Γ with them. It is weakly complete when ⊨ φ implies ⊢ φ, strongly complete when Γ ⊨ φ implies Γ ⊢ φ for all sets Γ, and strongly sound when Γ ⊢ φ implies Γ ⊨ φ for all sets Γ.',
      'The usual axioms of classical logic with the rule “from φ and φ → ψ infer ψ” are strongly complete and strongly sound.',
      UAL + '4.2.7',
      '(?:weakly|strongly) complete, strongly sound Hilbert system|Hilbert systems?',
    ],
    [
      'ded',
      'Deduction theorem',
      'A logic has a deduction theorem when some term x ∇ y satisfies: Γ ∪ {φ} ⊨ ψ holds exactly when Γ ⊨ φ ∇ ψ holds, for all sets Γ and all formulas φ and ψ. Such a ∇ is called a deduction term.',
      'In classical and in intuitionistic logic, x ∇ y is x → y. In the modal logic S4, when premises are assumed true in all worlds, it is □x → y.',
      UAL + '4.2.16',
      '(?<!local )deduction (?:theorem|terms?)',
    ],
    [
      'locded',
      'Local deduction theorem',
      'A logic has a local deduction theorem when there is a family of finite sets of binary terms such that: Γ ∪ {φ} ⊨ ψ holds exactly when, for some set I of the family, Γ ⊨ φ I ψ holds for all terms of I. Which set works may depend on Γ, φ and ψ. For an algebraizable logic this is the same as the congruence extension property relative to its quasivariety.',
      'The infinite-valued Łukasiewicz logic, with the sets {xⁿ → y} for n = 1, 2, 3, ….',
      'Blok and Pigozzi, Local deduction theorems in algebraic logic (1991)',
      'local deduction theorem',
    ],
    [
      'beth',
      'Beth definability property',
      'Let Γ be a set of formulas that contains new variables. Γ defines them implicitly when, in every model of Γ, the values of the old variables determine the values of the new ones. It defines them explicitly when, for each new variable r, some formula in the old variables has the same value as r in every model of Γ. The logic has the Beth property when implicit definitions are always explicit.',
      'In classical logic, r → p, r → q and (p ∧ q) → r define r implicitly, and the explicit definition is p ∧ q.',
      UAL + '4.3.1, 4.3.11 and 4.3.12',
      '(?<!weak |local )Beth(?: definability)? propert(?:y|ies)|Beth definability properties',
    ],
    [
      'weakbeth',
      'Weak Beth property',
      'The Beth property for strong implicit definitions only. An implicit definition Γ is strong when every model for the old variables that satisfies all consequences of Γ in the old variables can be extended to a model of Γ.',
      'Every logic with the Beth property has it.',
      UAL + '4.3.28 and 4.3.30',
      'weak Beth property',
    ],
    [
      'localbeth',
      'Local Beth property',
      'If a set of formulas defines new variables implicitly, then in each of its models every new variable has the same value as some formula in the old variables. This formula may differ from model to model.',
      'Classical logic has it.',
      UAL + '4.3.21 and 4.3.22',
      'local Beth property',
    ],
    [
      'ip',
      'Interpolation',
      'Interpolation for ⊨: whenever φ ⊨ ψ holds, some formula χ that contains only variables shared by φ and ψ satisfies φ ⊨ χ and χ ⊨ ψ. Interpolation for a connective ⇝: whenever φ ⇝ ψ is valid, some such χ makes φ ⇝ χ and χ ⇝ ψ valid.',
      'In classical logic, p ∧ q ⊨ q ∨ r, and q is an interpolant.',
      UAL + '4.4.1 and 4.4.15',
      '(?<!weak |local |\\(modelwise\\) )interpolation(?: for ⊨)?|interpolants?',
    ],
    [
      'weakip',
      'Weak (modelwise) interpolation',
      'Whenever φ ⇝ ψ is valid, every model has a formula χ, containing only variables shared by φ and ψ, such that φ ⇝ χ and χ ⇝ ψ are true in that model. The formula χ may differ from model to model.',
      'Every logic with interpolation for ⇝ has it.',
      UAL + '4.4.9',
      'weak \\(modelwise\\) interpolation',
    ],
    [
      'localip',
      'Local interpolation',
      'For every model and all formulas φ and ψ: if φ ⇝ ψ is true in that model, then some formula χ, containing only variables shared by φ and ψ, makes φ ⇝ χ and χ ⇝ ψ true in that model.',
      'Classical logic with the constants 0 and 1: if p → q is true in a model, then 0 or 1 lies between the values of p and q.',
      UAL + '4.4.7',
      'local interpolation',
    ],
    [
      'sc',
      'Structurally complete',
      'A rule is admissible when every substitution that makes all its premises valid also makes its conclusion valid. A logic is structurally complete when every admissible rule is a consequence: its premises ⊨ its conclusion.',
      'Classical logic is structurally complete. S4 is not: the rule from ◇p ∧ ◇¬p to q is admissible, because no substitution makes the premise valid.',
      'C. Bergman, Structural completeness in algebra and logic (1991)',
      'structural(?:ly)? complete(?:ness)?|admissible(?: rules?)?',
    ],
    [
      'post',
      'Post complete',
      'A logic is Post complete when no formula can be added to its valid formulas without making every formula derivable, where derivations may use substitution and the consequences of the logic.',
      'Classical logic is Post complete. Intuitionistic logic is not, because adding p ∨ ¬p gives classical logic.',
      STD,
      'Post complete(?:ness)?',
    ],
    [
      'hallden',
      'Halldén complete',
      'A logic with a disjunction ∨ is Halldén complete when, for all formulas φ and ψ without common variables, validity of φ ∨ ψ implies that φ is valid or ψ is valid.',
      'Classical logic is Halldén complete. The smallest normal modal logic K is not: □0 ∨ ◇1 is valid, but neither part is.',
      STD,
      'Halldén complete(?:ness)?',
    ],
    [
      'leibniz',
      'Leibniz congruence',
      'The largest congruence of 𝔄 such that no block contains both a designated and an undesignated element. It relates exactly the values that no formula can tell apart by its truth.',
      'In the Boolean algebra with 2 elements and D = {1}, it is equality.',
      STD,
      'Leibniz congruence',
    ],
    [
      'lindenbaum',
      'Lindenbaum algebra',
      'The algebra of all formulas in given variables, where two formulas count as equal when they have the same value in every model of a theory Γ.',
      'For classical logic with two variables and Γ empty, it is the free Boolean algebra with 16 elements.',
      UAL + '§3.3',
      'Lindenbaum(?:–Tarski)? algebras?',
    ],
  ].map(([key, title, def, ex, src, words, only]) => ({
    key,
    title,
    def,
    ex,
    src: src.endsWith('.') ? src : src + '.',
    words,
    only,
  }));
  const G = Object.fromEntries(L.map((e) => [e.key, e]));

  // Headings that are complete only together with the group they stand in.
  const AT = {
    Structure: { 'Generated by': 'generated', 'Directly indecomposable': 'indec' },
    Congruences: {
      Lattice: 'conlat',
      Permuting: 'cp',
      'Extension property': 'cep',
      Uniform: 'uniform',
      Regular: 'regular',
      'Fully invariant': 'finv',
      Types: 'types',
    },
    Commutator: { Center: 'center', '[∇, ∇]': 'comm' },
    'Lattice profile': {
      Distributive: 'dlat',
      Modular: 'mlat',
      'Upper semimodular': 'usm',
      Complemented: 'compl',
      'Relatively complemented': 'relcompl',
    },
    'The logic of 𝔄': { Compact: 'compact' },
  };
  const IN = '(?<![\\p{L}\\p{N}-])(?:',
    OUT = ')(?![\\p{L}\\p{N}-])';
  for (const e of L) e.re = new RegExp(IN + e.words + OUT, 'uiy');
  const any = (list) => new RegExp(IN + list.map((e) => e.words).join('|') + OUT, 'giu'),
    TEXT = any(L.filter((e) => e.only !== 'op')),
    OP = any(L);
  // The terms in a piece of text, as [start, end, key]. The longest term that starts at a place wins.
  function find(s, op) {
    const re = op ? OP : TEXT,
      out = [];
    let m;
    re.lastIndex = 0;
    while ((m = re.exec(s))) {
      const at = m.index;
      let best = null;
      for (const e of L) {
        if (e.only === 'op' && !op) continue;
        e.re.lastIndex = at;
        const q = e.re.exec(s);
        if (q && (!best || q[0].length > best[1] - at)) best = [at, at + q[0].length, e.key];
      }
      out.push(best);
      re.lastIndex = best[1];
    }
    return out;
  }

  /* ---------- the page: the first mention in each result or group becomes a button that opens the definition ---------- */
  const UNIT = '#g-res article,#g-info .fg,#g-panel .opk,#s-conds label,.fold .fb,#df-text',
    SKIP = 'button,a,select,option,input,textarea,code,h2,.pf,.ch,.terms,.prog,.row,.kn,.fh,#df-src';
  function mark(unit) {
    const title = unit.matches('article') && unit.querySelector('h3')?.textContent.trim(),
      op = unit.matches('.opk') || /^(What kind of algebra|Lattice profile)/.test(title || ''),
      group = title ? title.replace(/ (yes|no|undecided)$/i, '') : unit.dataset.f,
      skip = op ? SKIP.replace(',.terms', '') : SKIP,
      seen = new Set([...unit.querySelectorAll('.df')].map((b) => b.dataset.g)),
      nodes = [],
      isTitle = (p) => p.matches('dt,.rows summary span'),
      w = document.createTreeWalker(unit, 4);
    if (unit.id === 'df-text') seen.add(unit.dataset.g);
    while (w.nextNode()) {
      const t = w.currentNode,
        p = t.parentElement;
      if (t.data.length > 2 && !p.closest(skip) && p.closest(UNIT) === unit) nodes.push(t);
    }
    // the titles of facts and rows come first: every one of them is marked, and the text around them then does not repeat it
    nodes.sort((a, b) => isTitle(b.parentElement) - isTitle(a.parentElement));
    for (const t of nodes) {
      const s = t.data,
        p = t.parentElement;
      const own = isTitle(p) && (AT[group] || {})[s.trim()],
        l = own ? [[s.search(/\S/), s.trimEnd().length, own]] : find(s, op),
        parts = [];
      let k = 0;
      for (const [i, j, key] of l) {
        if (seen.has(key) && !isTitle(p)) continue;
        seen.add(key);
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'df';
        b.dataset.g = key;
        b.setAttribute('aria-haspopup', 'dialog');
        b.textContent = s.slice(i, j);
        if (i > k) parts.push(s.slice(k, i));
        parts.push(b);
        k = j;
      }
      if (!parts.length) continue;
      if (k < s.length) parts.push(s.slice(k));
      // in a flex or grid box each piece would become an item of its own
      if (/flex|grid/.test(getComputedStyle(p).display) && parts.length > 1) {
        const x = document.createElement('span');
        x.append(...parts);
        t.replaceWith(x);
      } else t.replaceWith(...parts);
    }
  }
  function watch(root) {
    const box = document.createElement('div');
    box.id = 'df';
    box.hidden = true;
    box.tabIndex = -1;
    box.setAttribute('role', 'dialog');
    box.setAttribute('aria-labelledby', 'df-t');
    root.append(box);
    let from = null,
      trail = [];
    const show = (key) => {
      const e = G[key];
      box.innerHTML = `<header><h3 id="df-t"></h3><button type="button" data-close>Close</button></header><div id="df-text" data-g="${key}"><p></p><p><b>Example.</b> <span></span></p></div><p id="df-src" class="sm"></p>${trail.length > 1 ? '<button type="button" data-back>Back</button>' : ''}`;
      box.querySelector('h3').textContent = e.title;
      box.querySelector('#df-text p').textContent = e.def;
      box.querySelector('#df-text span').textContent = e.ex;
      box.querySelector('#df-src').textContent = e.src === STD ? e.src : 'Source: ' + e.src;
      box.hidden = false;
      box.scrollTop = 0;
      place();
      box.focus({ preventScroll: true });
    };
    // under the term where there is room, otherwise above it; on a phone the style sheet puts the box at the bottom
    const place = () => {
      box.style.left = box.style.top = '';
      if (innerWidth <= 600 || !from?.isConnected) return;
      const r = from.getBoundingClientRect(),
        h = box.offsetHeight,
        w = box.offsetWidth;
      box.style.left = Math.max(12, Math.min(r.left, innerWidth - w - 12)) + 'px';
      const under = r.bottom + 8;
      box.style.top =
        (under + h <= innerHeight - 12
          ? under
          : r.top - h - 8 >= 12
            ? r.top - h - 8
            : Math.max(12, innerHeight - h - 12)) + 'px';
    };
    const close = (back) => {
      if (box.hidden) return;
      box.hidden = true;
      trail = [];
      if (back && from?.isConnected) from.focus({ preventScroll: true });
    };
    // in the capture phase, so that a term inside a row title does not open the row
    root.addEventListener(
      'click',
      (e) => {
        const b = e.target.closest('.df');
        if (!b) return;
        e.preventDefault();
        e.stopPropagation();
        if (box.contains(b)) trail.push(b.dataset.g);
        else {
          from = b;
          trail = [b.dataset.g];
        }
        show(b.dataset.g);
      },
      true,
    );
    box.addEventListener('click', (e) => {
      if (e.target.closest('[data-close]')) close(true);
      else if (e.target.closest('[data-back]')) {
        trail.pop();
        show(trail[trail.length - 1]);
      }
    });
    document.addEventListener('pointerdown', (e) => {
      if (!box.hidden && !box.contains(e.target) && !e.target.closest?.('.df')) close();
    });
    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && !box.hidden) {
        e.stopPropagation();
        close(true);
      }
    });
    addEventListener('resize', () => close());
    addEventListener(
      'scroll',
      (e) => {
        if (innerWidth > 600 && !box.contains(e.target)) close();
      },
      true,
    );
    for (const u of root.querySelectorAll(UNIT)) mark(u);
    const o = new MutationObserver((l) => {
      const U = new Set();
      for (const m of l) {
        if (!m.target.isConnected) continue;
        const u = m.target.closest(UNIT);
        if (u) U.add(u);
        for (const x of m.addedNodes)
          if (x.nodeType === 1) {
            if (x.matches(UNIT)) U.add(x);
            for (const y of x.querySelectorAll(UNIT)) U.add(y);
          }
      }
      for (const u of U) mark(u);
    });
    o.observe(root, { childList: true, subtree: true });
  }
  return { list: L, get: (k) => G[k], at: (group, text) => (AT[group] || {})[text], find, watch };
})();
if (typeof module !== 'undefined') module.exports = GLOSSARY;
