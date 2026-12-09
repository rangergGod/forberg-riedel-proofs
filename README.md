# Power sums between perfect powers and cycle counts in permutations

Two English research notes answer questions posed by Richard R. Forberg and Marko Riedel. Each note is accompanied by a Lean 4 project that can be checked independently.

## Forberg's fractional power sums

For fixed positive integers $p,q$, let $S(n)$ be the sum of $k^{p/q}$ over the integers strictly between $n^q$ and $(n+1)^q$. Forberg asked why the fractional parts approach a repeating pattern of rational limits. The proof constructs a rational polynomial $P$ with $S(n)-P(n)\to0$. A common denominator of its coefficients gives a period. The eventual sign of the error determines whether an integral polynomial value gives a fractional-part limit of zero or one. For fifth roots the three limits, in residue order, are $1/3,1,2/3$. [English paper](papers/forberg.pdf) · [Forberg's original comment on OEIS A247112](https://oeis.org/A247112)

The paper derives its polynomial and remainder bounds from Euler–Maclaurin summation. Lean proves the general periodic-limit theorem directly for the finite sums using an algebraic argument, and allows every integer numerator. It also checks the eight-term pattern for exponent $5/2$ and its exact floor for every $n\ge1$. The general Bernoulli coefficients and all-parameter remainder estimates in equations (2)–(4) belong to the paper proof. [Lean theorem](lean/ForbergPower/Forberg/Signed.lean) · [Rounding theorem](lean/ForbergPower/Forberg/Classes.lean) · [Formalization details](lean/ForbergPower/README.md)

## Riedel's cycle-count questions

Choose uniformly among the permutations of $n$ elements whose cycle lengths include every integer from one through the longest length $M$. In this class, $M$ is also the number of distinct lengths. Let $K$ count all cycles, including fixed points. Both conditional means are asymptotic to $\sqrt{2n}$. The paper also proves that $M/\sqrt{2n}$ converges to one in mean square and $K/\sqrt{2n}$ converges to one in mean absolute deviation. [English paper](papers/riedel.pdf) · [Riedel's question on distinct lengths](https://combinatorialsums.risc.jku.at/papers/dcs-statA.pdf#page=3) · [Riedel's question on total cycles](https://combinatorialsums.risc.jku.at/papers/dcs-statB.pdf#page=3)

Lean defines the mean over admissible permutations of $\{1,\ldots,n\}$ through their cycle decompositions. The final theorems prove both expectation limits, including the formulation in terms of distinct lengths. [Lean theorems](lean/RiedelCycles/Riedel.lean)

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan). Both projects specify Lean 4.24.0 and mathlib v4.24.0. From the repository root, run each block in a fresh shell.

```sh
cd lean/ForbergPower
lake exe cache get
lake build
lake env lean Audit.lean
```

```sh
cd lean/RiedelCycles
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The Forberg audit checks the transitive axiom dependencies of all 193 declarations in the public namespace. The Riedel audit prints the dependencies of the main expectation results. Both use only `propext`, `Classical.choice`, and `Quot.sound`. [Forberg audit output](verification/forberg-audit.txt) · [Riedel audit commands](lean/RiedelCycles/Audit.lean)

The files in [papers/src](papers/src) are the LaTeX sources of both PDFs. To rebuild, run `xelatex forberg.tex` and `xelatex riedel.tex` in that directory with the TeX Gyre Pagella text and math fonts installed.

OpenAI Codex assisted with the mathematical arguments, manuscript preparation and Lean formalizations. The papers cite the original questions and earlier related work.
