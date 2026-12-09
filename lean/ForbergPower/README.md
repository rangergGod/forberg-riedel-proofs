# Forberg's power sums in Lean 4

For integer numerator $p$, positive denominator $q$, and $n\ge1$, consider the **open** block

$$
S_{p,q}(n)=\sum_{n^q<k<(n+1)^q} k^{p/q}.
$$

This project verifies periodic convergence of the ordinary real fractional parts. It was written as a companion to *Periodic limits of fractional parts in power sums between consecutive perfect powers*. Forberg posed the question for positive fractional powers in the comments to [OEIS A247112](https://oeis.org/A247112).

## Main statements

All declaration names below are in the `Forberg` namespace.

| Result | Lean declaration |
| --- | --- |
| For any integer numerator and positive denominator, there is a positive period $D$. On each progression $Dm+r$, the ordinary fractional parts converge to a rational in $[0,1]$. | [forberg_signed_periodic](Forberg/Signed.lean) |
| For a natural numerator there is a rational polynomial $P$ with $S_{p,q}(n)-P(n)\to0$. Every positive common denominator of its coefficients works as a period. For that same $D$ and $r$, the floor, ceiling and nearest integer eventually equal $P(Dm+r)$ plus three rational constants. | [forberg_any_denominator](Forberg/Classes.lean) |
| For $q\ge2$, the polynomial has degree $p+q-1$ and leading coefficient $q$. | [approximation_degree](Forberg/Growth.lean) |
| For $q\ge2$, the three rounded sequences are eventually annihilated by $(E^D-1)^{p+q}$ for a common step $D$, where $E$ advances the index by one. Nearest integer is defined by $\lfloor x+1/2\rfloor$. | [forberg_recurrence_order](Forberg/SharpRecurrence.lean) |
| Integral exponents give exact polynomial sums. For $0<p<q$ the formalization also verifies the concrete integral-and-endpoint polynomial and the strictly negative error. | [integer_power_polynomial](Forberg/Endpoints.lean) and [proper_bounds](Forberg/Proper.lean) |
| Negative exponents in $(-1,0)$ have an explicit polynomial and a signed remainder estimate. Exponents at most $-1$ give a vanishing block sum, with its leading term for $q\ge2$. | [negative_proper_asymptotic_bound](Forberg/Negative.lean) and [negative_large_leading_term](Forberg/NegativeScale.lean) |

A period is a period of the **limiting pattern**. The fractional parts themselves can keep changing along each progression. The endpoint $1$ is included because values below an integer have fractional part approaching $1$.

## Examples checked on the actual sums

| Exponent | Result | Source |
| --- | --- | --- |
| $1/2$ | Fractional part tends to $1/6$. The floor is $n(2n+1)$ for every $n\ge1$. | [Concave.lean](Forberg/Concave.lean) |
| $3/2$ | Limit $1/40$, an exact floor, and the first error term $-1/(640n^4)$ with an explicit bound on the remainder. | [ThreeHalves.lean](Forberg/ThreeHalves.lean) |
| $5/2$ | In the order $n\bmod8=0,\ldots,7$, the limiting values are $(167,41,125,83,83,125,41,167)/168$. Eight is the least period and the floor equals that of the displayed polynomial for every $n\ge1$. | [Polynomial and all-block bound](Forberg/FiveHalves.lean) and [table, floor and limits](Forberg/FivePattern.lean) |
| $1/5$ | On $3m,3m+1,3m+2$ the limits are $1/3,1,2/3$, respectively. | [FifthRoots.lean](Forberg/FifthRoots.lean) |

## How the general proof works

For $q\nmid p$, let $y=k^{1/q}$ and $t=(k+1)^{1/q}/k^{1/q}-1$ at $k\ge1$. Then $U=(1+t)^q-1=1/k$ and $0<t\le1/k$. Choose a finite rational linear combination $H(k)$ of the powers $y^{p+q-jq}$. The coefficients are chosen successively to cancel the lowest powers of $t$ in the polynomial for $H(k+1)-H(k)-k^{p/q}$. Each step divides by the nonzero leading coefficient of the next basis polynomial. This construction and its exact polynomial identity are proved in [Primitive.lean](Forberg/Primitive.lean).

The one-step error factors into a positive factor and a rational polynomial evaluated at $t$. Near zero on the positive side, that polynomial is identically zero or has a fixed strict sign. The canceled powers of $t$ also bound the absolute error by $C/k$. Summing over the block preserves the sign, and the absolute sum is at most $C((1+1/n)^q-1)$ for large $n$, which tends to zero. At the two endpoints, $H(n^q)$ and $H((n+1)^q)$ are rational polynomials in $n$. Telescoping and subtracting the left endpoint give the polynomial for the open block. See [LocalError.lean](Forberg/LocalError.lean), [BlockError.lean](Forberg/BlockError.lean) and [Endpoints.lean](Forberg/Endpoints.lean).

A common coefficient denominator makes the polynomial values differ by integers on a residue class. The vanishing error then gives the limit. At an integral polynomial value, an eventually negative error gives limit $1$, and an eventually nonnegative error gives limit $0$. See [Denominator.lean](Forberg/Denominator.lean) and [Fraction.lean](Forberg/Fraction.lean).

**Scope of the certificate.** The general proof above is algebraic. The full parameterized Bernoulli formula and the first omitted Euler–Maclaurin term in equations (2)–(4) of the companion paper have not all been identified with the Lean construction. The special-case formulas listed above have independent proofs in the project.

## Reproduce the check

The toolchain is Lean 4.24.0. The manifest pins mathlib to commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and records its transitive dependencies. With [Elan](https://github.com/leanprover/elan) installed, run these commands in the project root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the types and axiom sets of representative results. It also checks every declaration under the public `Forberg` namespace, following transitive dependencies, and exits with an error for any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The deliverable contains the source and dependency lockfile, without compiled caches.
