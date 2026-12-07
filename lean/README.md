# Fpt in Lean

This lean repository contains a full formalization of Fpt-A, and of Sections 2.1-2.3 of Fpt-B in the case p=3, which basically covers the deduction of Theorem 1.1 and its corollaries from an existentially definable pole predicate, as well as the construction of such a pole predicate in characteristic 3.

The comparator challenge checked with `con-leche --compare` is Theorem 1.1 in the case p=3: There is an existential formula phi_3(x,u) in the language of rings that uniformly defines F_q[u] in F_q(t), for all q=3^n. 

The formalization was obtained with GPT 6.2-Astra, GPT 6.2-Sol and Claude Opus 5.5.

The rest of this README.md is AI geneated.

## Content and checks

The [main theorem](Fpt/Section03/CharThree/CompleteDescent.lean) is `Fpt.CharThree.characteristicThreePolynomialRing`. Its proof uses only `propext`, `Classical.choice`, and `Quot.sound`. For other characteristics, the [Section 2 reduction](Fpt/Section02/RingLanguage.lean) takes the pole predicate as a hypothesis. The section and result numbers below follow Fpt-62.

On a fresh checkout, run `lake run patch-deps` and then `lake build Fpt` from this directory. Import `Fpt` to use the results. [Toolchain](lean-toolchain) · [Lake configuration](lakefile.lean)

The comparator challenge for Theorem 1.1 in characteristic three states the result using only Mathlib. From the directory containing this README, run `lake comparator --config=FptComparator/config.json` with Lean 4.35.0 on Linux with Bubblewrap (`bwrap`) installed. To compile both files with native Lean on Windows, run `lake build FptChallenge FptSolution`. [Challenge](FptComparator/Challenge.lean) · [Solution](FptComparator/Solution.lean) · [Configuration](FptComparator/config.json)

The characteristic-3 case of Theorem 1.1 was independently verified against its Lean challenge using `con-leche --compare` in verified mode. The checker accepted 376,828 solution declarations and confirmed that the solution justifies `FptComparator.theorem_1_1_char_three`, the single hole in the challenge. The run took 23 minutes 47 seconds with four workers. [SHA-256 checksums of the two Lean 4.35.0 exports](FptComparator/SHA256SUMS) · [Checker source revision](https://github.com/leanprover/con-leche/commit/e93680820f518c341ef632aa456bd66fe421c8fc)

To repeat the comparison with these exports, run `con-leche --jobs=4 --progress=30s --compare challenge.ndjson solution.ndjson`. The Fpt sources are archived under `lean/` in Git commit `9d90f968bbca7bb633fdf812ee2ee2b28ed23d61`. The checker was built with Lean 4.36.0. The SHA-256 of the Windows checker executable is `0cdaf8942f7801bfaaa885147800d1fb2fa77a4d721dea3700f69c2697ce1ade`.

## Libraries, credits and licenses

The following are the five direct Lake dependencies and the separately adapted source files. The [manifest](lake-manifest.json) pins the dependency revisions, including transitive packages. The [patches](patches) reconcile overlapping declarations in the pinned libraries.

| Source | Where it is used |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Throughout, including rational function fields, elliptic curves and the first-order ring language of the challenge. |
| [Cameron Freer's Hilbert10](https://github.com/cameronfreer/hilbert10) | DPRM over the natural numbers for Section 2's arithmetic translation and the computability reductions for Section 1. [DPRM interface](Fpt/References/MatiyasevichRobinsonDavisPutnam.lean) |
| [Weil conjectures formalization](https://github.com/formal-arithmetic-geometry/weil-conjectures/tree/2312277d9fb6bd4e1b92a15e9d9c5854e2dc8ea6#authors) by Bin Dong, Nailin Guan, Jiedong Jiang, Ruochuan Liu, Christian Merten, Xiangyu Pan, Tingxiao Shi, Bin Wu, Edison Xie and Wei Yang | Hasse–Weil and smooth proper compactification for the Chebotarev argument in Section 3, and algebraic geometry for the constant-curve argument. [Point count](Fpt/References/RosenHasseWeil.lean) |
| [NYLL / ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory), [Naganori Yamaguchi](https://n-yamaguchi-0729.github.io/NYLL/) | Places, completions, norm and reciprocity results in Section 3's local and global duality arguments. [Local Hilbert symbols](Fpt/References/MilneTate/LocalHilbertComparison.lean) |
| [Tau Ceti Project](https://github.com/TauCetiProject/TauCeti), incubated by the Lean FRO and the Mathlib Initiative | Elliptic-curve isogenies in the constant-curve proof and translation and point bounds for local evaluations. [Isogeny action](Fpt/References/MilneConstant/WeierstrassIsogenyAction.lean) |
| [Anthropic's Fermat's Last Theorem formalization](https://github.com/anthropics/fermats-last-theorem) | Adapted files on reduction of Weierstrass points, including compatibility with addition, for Section 3's local calculations. [Adapted modules](Fpt/References/FermatsLastTheorem) |

The original Fpt code and documentation carry the [academic noncommercial license](LICENSE). The five pinned libraries carry Apache 2.0 licenses. The adapted FLT files retain their own [Apache 2.0 license](Fpt/References/FermatsLastTheorem/LICENSE), [notice](Fpt/References/FermatsLastTheorem/NOTICE) and per-file source credits.

## Section 1. Statements and corollaries

The [statements](Fpt/Section01/Statements.lean) and [preliminaries](Fpt/Section01/Preliminaries.lean) fix the field and formula conventions. The corollaries use Theorem 1.1 as a hypothesis, so their proofs apply in every characteristic where that hypothesis is supplied. Lean makes the undecidability reduction an explicit computable map on Gödel numbers. For algebraic extensions of the constants, it specializes the finitely many witness coefficients to a finite field. The polynomial-ring and presentation results used here have separate formalizations. [Statements](Fpt/Section01/Statements.lean) · [Sentence reduction](Fpt/Section01/PolynomialTheoryReduction.lean) · [Specialization](Fpt/References/RationalSpecialization.lean) · [Demeyer](Fpt/References/DemeyerTheorem.lean) · [Denef](Fpt/References/Denef.lean) · [Pasten](Fpt/References/PastenListability.lean)

| Result | Lean declaration |
| --- | --- |
| 1.2, undecidability over a finite constant field | [`Fpt.undecidability_finite_constants`](Fpt/Section01/FrobeniusConsequences.lean) |
| 1.3, definability with and without named parameters | [`Fpt.finite_field_dprm_intrinsic`](Fpt/Section01/Corollaries.lean) |
| 1.4, bounded existential rank | [`Fpt.finite_field_existential_rank`](Fpt/Section01/Corollaries.lean) |
| 1.5, algebraic extensions of the constants | [`Fpt.algebraic_constants`](Fpt/Section01/Consequences.lean) and [`Fpt.polynomial_diophantine`](Fpt/Section01/NamedParameter.lean) |
| 1.6, undecidability with the indeterminate named | [`Fpt.undecidability_arbitrary_constants`](Fpt/Section01/FrobeniusConsequences.lean) |

## Section 2. From a pole predicate to the polynomial ring

| Subsection | Entry module |
| --- | --- |
| 2.1 The Frobenius orbit predicate | [FrobeniusOrbits](Fpt/Section02/FrobeniusOrbits.lean) |
| 2.2 The depth bound | [Depth](Fpt/Section02/Depth.lean) |
| 2.3 The height bound | [Height](Fpt/Section02/Height.lean) |
| 2.4 Interpreting arithmetic | [InterpretingArithmetic](Fpt/Section02/InterpretingArithmetic.lean) |
| 2.5 The power predicate | [PowerGeometry](Fpt/Section02/PowerGeometry.lean) |
| 2.6 Encoding polynomial coefficients | [EncodingEvaluation](Fpt/Section02/EncodingEvaluation.lean) |
| 2.7 Recovering arbitrary constant coefficients | [RecoveringConstants](Fpt/Section02/RecoveringConstants.lean) |

The soundness clause covers constant parameters; only the polynomial-input clause requires a nonconstant parameter. Lean first carries out the construction in its own formula syntax, then proves the reduction for Mathlib's existential ring formulas. In the coefficient argument it uses finite polynomial certificates for the common polynomial and the Artin–Schreier identities. Checking these identities gives the numerical predicate needed in the field formula. [Certificate construction](Fpt/Section02/CertificateConstruction.lean) · [Verification](Fpt/Section02/CertificateEnumeration.lean) · [Field formula](Fpt/Section02/CoefficientFormula.lean) · [Mathlib formulation](Fpt/Section02/RingLanguage.lean)

## Section 3. The characteristic-three pole predicate

Sections 3.1 and 3.2 supply the Kummer and Selmer sequences, localization and the comparison of two Selmer groups under a common quadratic twist. Section 3.3 constructs the two quartics and the twist. The prime-selection argument lowers the sum of the two Selmer orders until each marked line is the whole group. The resulting affine points give the pole predicate. [General descent](Fpt/Section03/General/Descent.lean) · [Conditional construction](Fpt/Section03/General/ConditionalConstruction.lean) · [Simultaneous descent](Fpt/Section03/CharThree/SimultaneousDescent.lean) · [Final theorems](Fpt/Section03/CharThree/CompleteDescent.lean)

The local comparison at a new ramified prime uses the intersection of Kummer images under quadratic twist, expressed through a norm subgroup. [Morgan norm-intersection argument](Fpt/References/MorganNormIntersection.lean)

Three literature inputs account for much of the difference in length between the manuscript and Lean.

- **Rosen, Chebotarev.** Lean derives the prime-selection statement from a Hasse–Weil count on a smooth proper curve. A uniform estimate for the omitted boundary points transfers the count to the affine twist and gives primes of arbitrarily large admissible degree. [Boundary estimate](Fpt/References/RosenBoundary.lean) · [Chebotarev theorem](Fpt/References/RosenChebotarev.lean)
- **Poonen–Stoll and Cassels–Tate duality.** The application uses the elliptic, two-primary case with a Selmer group of order two. Lean proves the diagonal pairing identity needed for the marked class. Once the two-primary part of Sha is finite and cyclic, the rank-one comparison forces it to vanish. Local cup products and the global trace formula are made explicit through quadratic norm and tame-symbol calculations. [Rank-one comparison](Fpt/References/MilneCasselsTate/RankOneComparison.lean) · [Reciprocity](Fpt/References/BrauerReciprocity/TameGlobalTrace.lean) · [Application to the marked lines](Fpt/Section03/CharThree/LiteratureDescent.lean)
- **Milne, constant curves.** The formalization proves the two-primary input for the marked quartic twists. It relates locally soluble cocycles to geometric characters and reduces their realization to a comparison of homomorphisms on two-adic Tate modules. A finite-model argument labels the relevant projective embeddings by linear relations among sections over the finite ground field. This supplies the finiteness step in the Tate-module argument. [Geometric Kummer criterion](Fpt/References/MilneConstant/ShaGeometricKummer.lean) · [Finite-model argument](Fpt/References/MilneConstant/ProjectiveDegreeEquations.lean) · [Constant-curve result](Fpt/References/MilneConstant.lean)
