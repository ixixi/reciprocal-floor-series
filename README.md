# Reciprocal floor series

[Preprint (PDF)](paper/preprint.pdf) · [LaTeX source](paper/reciprocal-floor-series.tex)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean 4 proof under its stated hypotheses. The proofs assume no unproved external theorems. The [elementary](checks/Verify.lean), [integer-base](checks/IntegerExact.lean) and [combined](adelic/Verify.lean) checks show that the transitive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

## Two numbers of irrationality exponent eight whose sum has exponent two

Take $A=3/2$ and split the following series into its terms with even and odd indices.

$$
S=\sum_{j\ge 1}\frac{1}{\lfloor A^{3^j}\rfloor}
=S_{\mathrm{even}}+S_{\mathrm{odd}}.
$$

The two subsums are **algebraically independent** over $\overline{\mathbb{Q}}$. Their sum is much harder to approximate by rationals than either subsum. Its irrationality exponent drops to the smallest possible value for an irrational number.

$$
\mu(S_{\mathrm{even}})=\mu(S_{\mathrm{odd}})=8,\qquad \mu(S)=2.
$$

Here $\mu(x)$ is the supremum of the exponents $\nu$ for which $0<|x-p/q|<q^{-\nu}$ holds for infinitely many rationals $p/q$ with $q>0$.

The same phenomenon occurs for every nonintegral rational $A>1$. Splitting the indices into residue classes modulo $k\ge 2$ gives $k$ algebraically independent subsums, each of exponent $3^k-1$. See the [application of Theorems 1.1 and 1.2 on p. 2](paper/preprint.pdf#page=2).

## Only the positions of the nonzero terms matter

Why does putting the terms back change the exponent? For sufficiently long partial sums, the next nonzero term controls the tail. Clearing the partial sum with the product of the floor denominators gives a lower bound on the irrationality exponent. [Theorem 1.1, p. 1](paper/preprint.pdf#page=1) shows that this bound is exact, even with changes of sign.

Let $A>1$ be rational and nonintegral. Let $(a_j)_{j\ge 1}$ take values in a finite subset of $\mathbb{Q}$ and have infinitely many nonzero terms, at indices $j_1<j_2<\cdots$. Then

$$
x=\sum_{j\ge 1}\frac{a_j}{\lfloor A^{3^j}\rfloor}
\qquad\text{is irrational, and}\qquad
\mu(x)=\limsup_{\ell\to\infty}
\frac{3^{j_{\ell+1}}}{\sum_{k=1}^{\ell}3^{j_k}}\ \ge\ 2.
$$

For a reduced rational $A$ with $1<A$ and $A.\mathrm{den}\ne 1$, [FloorAdelic.exponent_eq](adelic/FloorAdelic/Separation.lean) uses `separation_rat` to supply the separation estimate required by `exponent_eq_of_separation`. It applies to every infinite support, including consecutive indices and arbitrarily long gaps.

The lower bound and irrationality hold for every real $A>1$. In particular, an infinite limsup gives a Liouville number. A fixed common denominator clears the finite coefficient alphabet, and reducing the partial sums to lowest terms can only improve the lower bound.

For **integer** $A>1$, once the coefficients are cleared, the last denominator clears the entire partial sum. We give an elementary proof that the exponent is $\limsup_k 3^{j_{k+1}-j_k}$, including the value $+\infty$. With every coefficient equal to one this gives three, while the nonintegral formula gives two.

## Which finite exponents occur?

For the nonintegral rational bases above, $6$ and $8$ occur but $7$ is impossible. [Theorems 1.3 and 1.4, pp. 2–3](paper/preprint.pdf#page=2) explain the gaps in the spectrum.

Let $C$ be the middle-thirds Cantor set and $T$ the shift on its ternary digits $0,2$, with $T(1)=1$. For $t>0$, [spectrum_iff](adelic/FloorAdelic/Realization.lean) gives

$$
2/t\text{ occurs}\quad\Longleftrightarrow\quad t\in C\quad\text{and}\quad t\le T^k(t)\quad(k\ge 0).
$$

The spectrum has Hausdorff dimension $\log 2/\log 3$ and its Hausdorff measure in this dimension is zero. [NullSpectrum](adelic/FloorAdelic/NullSpectrum.lean) proves `finiteSpectrum_null` by separating a Cantor subset from a small scaled copy. [Coding](adelic/FloorAdelic/Coding.lean) proves `finiteSpectrum_dim` using a Hölder map that reads free ternary digits as binary digits.

Coefficients in $\lbrace 0,1\rbrace$ suffice. The construction alternates runs of ones with reversed prefixes of the digit sequence of $t$. Filling any selection of the zeros preserves the exponent if infinitely many blocks remain intact.

If $k$ is the largest number of consecutive omissions recurring arbitrarily late, the exponent lies between $2\cdot 3^k$ and $3^{k+1}-1$. The first bands are $\lbrace 2\rbrace,[6,8],[18,26]$. Both endpoints occur.

The lower endpoint $2\cdot 3^k$ holds whenever runs of $k$ omissions recur arbitrarily late and every window of fixed length sufficiently far along the sequence has at most $k$ omissions. See `FloorAdelic.thin_exponent`.

The [gap test](adelic/FloorAdelic/Gaps.lean) enumerates every complementary interval in $[2,\infty)$ by checking a rational midpoint. Both $13/2$ and $54/7$ occur but nothing strictly between them does.

For $k\ge1$ the part of the spectrum in $[2\cdot3^k,3^{k+1}-1]$ has [dimension](adelic/FloorAdelic/BandDimension.lean) $\log\lambda_k/\log 3$, where $\sum_{j=1}^{k+1}\lambda_k^{-j}=1$. Its [Hausdorff measure](adelic/FloorAdelic/BandNull.lean) in that dimension is zero. For $k=1$ the root is the golden ratio.

## Algebraic independence

For all integers $B,d\ge2$, the same recurrent-row criterion below holds for $\sum_{n\ge0} c_n B^{-d^{n+1}}$. The [elementary proof](ReciprocalFloorSeries/IntegerIndependent.lean) isolates a coefficient using digit sums and directional derivatives.

Let $A>1$ be rational, including integers, and let $c_n$ be a sequence in a finite subset of $\mathbb Q^r$. Suppose every nonzero rational linear form is nonzero on infinitely many $c_n$. Then

$$
\left(\sum_{n\ge 0}\frac{c_{n,i}}{\lfloor A^{3^{n+1}}\rfloor}\right)_{i=1}^r
$$

is algebraically independent over $\overline{\mathbb Q}$. The [converse](adelic/FloorAdelic/Criterion.lean) follows from an eventual linear relation. The criterion allows consecutive nonzero rows and zero rows in any positions. In particular, the series with every coefficient equal to one is transcendental. Its exponent is two at nonintegral rational bases and three at integer bases.

### Optimal delay in the polynomial test

Let $X_n=A^{3^{n+1}}$ and let $U_n$ be the sum over $i<n$. For a nonintegral rational base $A>1$, [optimal_delay](adelic/FloorAdelic/OptimalDelay.lean) determines exactly when $L$ steps suffice for every finite rational alphabet, every polynomial $P$ in $r\ge1$ variables of total degree at most $D$ and every $C>0$. The test is

$$
|P(U_{n+L})|\le C/X_{n+L}\quad\Longrightarrow\quad P(U_n)=0.
$$

For all sufficiently large $n$ this must hold for every allowed word of length $n+L$. The cutoff may depend on the alphabet, $P$ and $C$. The necessary and sufficient condition is

$$
3^{L+1}>D+\mathbf 1_{r\ge2}\lfloor D/3\rfloor.
$$

For degree seven one step suffices in one variable and two steps are necessary and sufficient in two variables. The [counterexample](adelic/FloorAdelic/DelayLower.lean) uses $Z_1(Z_1^3-Z_2)^2$ on two consecutive letters. Necessity holds for every real base $A>1$.

* [SharpOrder](adelic/FloorAdelic/SharpOrder.lean) bounds cancellation in reciprocal variables after clearing denominators. [SharpUpper](adelic/FloorAdelic/SharpUpper.lean) applies this bound to a window starting before the prefix ends.
* [Projection](adelic/FloorAdelic/Projection.lean), [Peel](adelic/FloorAdelic/Peel.lean) and [Residues](adelic/FloorAdelic/Residues.lean) remove the earlier floor variables from a short polynomial relation. Grouping powers of $X$ by their residues then gives a nonzero integer row.
* [Descent](adelic/FloorAdelic/Descent.lean), [Span](adelic/FloorAdelic/Span.lean) and [Forward](adelic/FloorAdelic/Forward.lean) compare the relations at two cuts in a word. [Basis](adelic/FloorAdelic/Basis.lean) constructs a rational basis on an infinite set of indices. For a nonintegral rational base $A>1$, [Proposition 5.3](adelic/FloorAdelic/CutSelection.lean) applies on any prescribed diagonal subsequence, even when the words of different lengths are unrelated. Every subtuple of the ordered products that is linearly independent over the rationals remains linearly independent over the field generated by $X_n$ and the next $L$ floors.
* [WindowTest](adelic/FloorAdelic/WindowTest.lean) applies the adelic estimate to the translated polynomial. [Partial](adelic/FloorAdelic/Partial.lean) and [Failure](adelic/FloorAdelic/Failure.lean) check the uniform bounds for actual prefixes. The existing theorem `Family.independent_of_prefix` passes to the limit.

For every **real** base $A>1$, the same equivalence holds if the gaps between consecutive nonzero rows tend to infinity. See `FloorAdelic.sparse_independence_iff`. Here the long gaps force polynomial relations at the limit to hold at every sufficiently late partial sum.

## Proof of the upper bound

For each fixed width and finite alphabet, [power_separation_rat](adelic/FloorAdelic/Separation.lean) gives one threshold for all blocks and all positive signed sums $B$ of powers of three at the nonzero positions. For every sufficiently large integer $m$, with $X=A^m$ and $R=\sum_{j<L} c_j/\lfloor X^{3^j}\rfloor$, it proves

$$
1\le q\le X^{B-1}\quad\Longrightarrow\quad |qR-p|\ge X^{-B-1}.
$$

* [Degree](adelic/FloorAdelic/Degree.lean) and [Exchange](adelic/FloorAdelic/Exchange.lean) bound the degrees of a primitive polynomial relation by comparing bases at the real place and the primes of the numerator and denominator of $A$.
* [Graph](adelic/FloorAdelic/Graph.lean) adjoins a polynomial value to independent integer sequences. Its defining relation lets the real basis use a high-degree component. [Pair](adelic/FloorAdelic/Pair.lean) excludes two simultaneously small forms, including when the integers satisfy a polynomial relation.
* [Approximation](adelic/FloorAdelic/Approximation.lean), [Steps](adelic/FloorAdelic/Steps.lean) and [Digits](adelic/FloorAdelic/Digits.lean) construct two polynomial approximants with nonzero constant determinant in the power variable. Cubing and adding one simple pole implement the three signed digits.
* [Specialize](adelic/FloorAdelic/Specialize.lean) and [Block](adelic/FloorAdelic/Block.lean) evaluate the formal errors at the actual floors. The existing [denominator selection argument](ReciprocalFloorSeries/Upper.lean) then yields the upper bound.

The moving coordinates themselves are also algebraically independent as sequence germs on any infinite subsequence ([Ternary](adelic/FloorAdelic/Ternary.lean)). This separate result concerns the denominators before summation.

## Lean statements

The series definitions are in `ReciprocalFloorSeries`. The main proofs are in `FloorAdelic`. The index `n` represents $j=n+1$. The exponent is the supremum of the nonnegative real exponents permitted by mathlib's `LiouvilleWith`, with values in the extended nonnegative reals. Allowing a constant in the error bound preserves the supremum.

| File | Main declarations |
|---|---|
| [Lower](ReciprocalFloorSeries/Lower.lean) | `growth_le_exponent`, `irrational_series`, `exponent_top`, `two_le_growth` |
| [Subsequence](ReciprocalFloorSeries/Subsequence.lean) | `growth_eq_subsequence`, `subsequence_lower` |
| [IntegerBase](ReciprocalFloorSeries/IntegerBase.lean) | `integer_base_lower`, `growth_ones`, `integer_base_strict` |
| [IntegerExact](ReciprocalFloorSeries/IntegerExact.lean) | `integer_base_exact`, `integer_base_ones_tsum`, `integer_base_gap`, `integer_base_unbounded_gaps` |
| [Window](ReciprocalFloorSeries/Window.lean) | `Window.next_digit`, `Window.eventual_mass` |
| [Upper](ReciprocalFloorSeries/Upper.lean) | `Window.Separation`, `exponent_eq_of_separation` |
| [Family](ReciprocalFloorSeries/Family.lean) | `Family.PrefixEstimate`, `Family.independent_of_translates` |
| [Stability](ReciprocalFloorSeries/Stability.lean) | `Family.independent_of_stable`, `Family.independent_of_prefix` |
| [Sparse](ReciprocalFloorSeries/Sparse.lean) | `Family.stable_of_sparse`, `Family.independent_sparse` |
| [PowerEstimates](adelic/FloorAdelic/PowerEstimates.lean) | `GeneralWeights.select_rows`, `GeneralWeights.principal_degree`, `GeneralWeights.graph_degree` |
| [GeneralFloors](adelic/FloorAdelic/GeneralFloors.lean) and [PowerGrowth](adelic/FloorAdelic/PowerGrowth.lean) | `powers_ne`, `powers_independent`, `GeneralWeights.polynomial_growth` |
| [RationalFrame](adelic/FloorAdelic/RationalFrame.lean) | `Approx.Rational.den_eq`, `Approx.Rational.num_eq`, `Approx.Rational.rows` |
| [RationalProjection](adelic/FloorAdelic/RationalProjection.lean) | `Projection.Rational.power_polynomial`, `Projection.Rational.descend` |
| [CutSize](adelic/FloorAdelic/CutSize.lean) and [CutSequence](adelic/FloorAdelic/CutSequence.lean) | `Homogeneous.half_growth`, `Homogeneous.coordinates_eq`, `Homogeneous.cut_on_subsequence` |
| [CutSelection](adelic/FloorAdelic/CutSelection.lean) | `Homogeneous.select_cuts`, `Homogeneous.cut_independence` |
| [Separation](adelic/FloorAdelic/Separation.lean) | `FloorAdelic.separation_rat`, `FloorAdelic.exponent_eq` |
| [Prefix](adelic/FloorAdelic/Prefix.lean) | `FloorAdelic.prefix_estimate_rat`, `FloorAdelic.algebraic_independence` |
| [OptimalDelay](adelic/FloorAdelic/OptimalDelay.lean) | `FloorAdelic.optimal_delay`, `FloorAdelic.seventh_degree` |
| [Criterion](adelic/FloorAdelic/Criterion.lean) | `rational_independence_iff`, `sparse_independence_iff` |
| [Spectrum](adelic/FloorAdelic/Spectrum.lean) | `growth_finite_iff`, `exponent_band`, `growth_sparse_blocks` |
| [Classes](adelic/FloorAdelic/Classes.lean) and [Deletions](adelic/FloorAdelic/Deletions.lean) | `residue_independent`, `residue_exponent`, `residue_sum_exponent`, `deletion_exponent` |
| [Orbit](adelic/FloorAdelic/Orbit.lean) and [Realization](adelic/FloorAdelic/Realization.lean) | `orbit_necessary`, `Follows.growth_eq`, `template_exponent`, `spectrum_iff` |

## Independent statements

In `adelic/`, run `lake env lean -DwarningAsError=true CommonSupport.lean` after the build. [The common-support example](adelic/CommonSupport.lean) proves algebraic independence for the recurrent rows $(1,1)$ and $(1,2)$ in the comparison with Kaneko.

Run `lake env lean -DwarningAsError=true Delay.lean` for the [zero-delay counterexample](adelic/Delay.lean). With $P(Z)=Z^4$, a final one after a string of zeros defeats the test at $L=0$ for every real $A>1$ and every $C>0$.

In `adelic/`, [SeriesReview/Challenge.lean](adelic/SeriesReview/Challenge.lean) states the exponent formula, the two independence criteria for rational and integer bases, the spectrum criterion and the optimal delay in mathlib notation. Run `lake build SeriesReview.Challenge SeriesReview.Solution` before `lake comparator`. Only the challenge has proof placeholders. The [solution](adelic/SeriesReview/Solution.lean) imports the proofs directly.

## Reproduction

For the exact exponent and algebraic independence without sparsity, use the combined build below. The smaller build is available to downstream users of the elementary results.

### Elementary library

Use Git and elan. The toolchain selects Lean 4.35.0 and the manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Cases.lean
lake env lean checks/Verify.lean
```

The [audit](checks/Verify.lean) checks 38 declarations.

[Integer-base checks](checks/IntegerExact.lean) cover ten more declarations and four examples. Run `lake env lean -DwarningAsError=true checks/IntegerExact.lean`. The replay with con-ron accepted 18,263 declarations including dependencies.

### Combined build for all results

Run these commands from the repository root. This Lake package compiles the same series sources from the parent directory and the adelic modules together. It uses Lean 4.35.0-rc3, [mathlib 5e0c4e5](https://github.com/leanprover-community/mathlib4/tree/5e0c4e5239cb0a2d86d68a884bf52cfd963fce22) and Ralf Stephan's [Subspace-Theorems e345643](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). The degree and growth arguments use the weighted polynomial spaces, rational change of basis and nonvanishing results from [rational-power-floor-rigidity a147eeb](https://github.com/ixixi/rational-power-floor-rigidity/tree/a147eebc0af28253edcc41e120dff2aa98cf0581). No compiled modules cross the toolchain boundary.

```bash
cd adelic
lake resolve-deps
lake exe cache get
lake build ReciprocalFloorSeries
lake build
lake env lean -DwarningAsError=true Cases.lean
lake env lean -DwarningAsError=true Verify.lean
```

The [combined audit](adelic/Verify.lean) checks 212 declarations.

With `leanexport` and `con-ron` on the executable path, replay the combined check in Bash from `adelic/`.

```bash
mapfile -t names < <(awk '/^#print axioms/ {print "FloorAdelic."$3}' Verify.lean)
out=$(mktemp)
lake env leanexport FloorAdelic -- "${names[@]}" > "$out"
lake env con-ron --jobs=6 "$out"
rm "$out"
```

OpenAI Codex developed the Lean proofs.

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584550) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
