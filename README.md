# Reciprocal floor series

This Lean 4 library proves a lower bound for the irrationality exponent of a signed series. Let $A>1$ be real. For a sequence of rational numbers $(a_j)_{j\ge 1}$ taking only finitely many values, write $j_1<j_2<\cdots$ for the indices of its nonzero terms. Assume there are infinitely many such indices. Then

$$
x=\sum_{j\ge 1}\frac{a_j}{\lfloor A^{3^j}\rfloor}
\qquad\text{is irrational, and}\qquad
\mu(x)\ \ge\ \limsup_{\ell\to\infty}
\frac{3^{j_{\ell+1}}}{\sum_{k=1}^{\ell}3^{j_k}}\ \ge\ 2.
$$

In particular, an infinite limsup gives a Liouville number. The proof uses the product of the denominators as a common denominator after clearing the coefficients. Reduction of the fraction can only help. Eventually the first omitted nonzero term dominates the remaining tail, even with signed coefficients.

For **integer** $A>1$, the last denominator clears the entire partial sum. We prove $\mu(x)\ge3$ in this case. With every coefficient equal to one the displayed limsup is two, so equality fails.

## Algebraic independence

Let $c_n$ be a sequence in a finite subset of $\mathbb Q^r$. Suppose each nonzero rational linear form is nonzero on infinitely many $c_n$. If the gaps between consecutive nonzero rows tend to infinity, then

$$
\left(\sum_{n\ge 0}\frac{c_{n,i}}{\lfloor A^{3^{n+1}}\rfloor}\right)_{i=1}^r
$$

is algebraically independent over $\overline{\mathbb Q}$ for every real $A>1$. The proof of `Family.independent_sparse` bounds denominators of polynomial evaluations at partial sums. A relation at the limit would persist at every sufficiently long prefix. Successive prefixes then force the relation to vanish along each recurrent direction. These directions span $\mathbb Q^r$.

## Open formalization goals

For nonintegral rational $A>1$, the two goals are equality in the exponent bound for arbitrary infinite support and algebraic independence under the linear form condition alone. Two reductions isolate the missing estimates.

- `Window.Separation` bounds the distance from a **finite** block to rational numbers at scales selected by signed ternary sums. The proof of `exponent_eq_of_separation` includes the choice of block and index for each denominator.
- `Family.PrefixEstimate` uses a fixed number of additional terms to test polynomial values. It implies that every relation at the limit holds at all sufficiently long prefixes. The conclusion of `Family.independent_of_prefix` includes dense sign rows.

Both estimates remain hypotheses. The separate [adelic target](adelic/FloorAdelic.lean) verifies the product inequality from the Subspace Theorem for rational vectors in general position. For nonintegral rational $A>1$, [`window_ne`](adelic/FloorAdelic/Ternary.lean) proves that for any fixed $L\ge 1$ and nonzero rational polynomial $P$,
$$
 P(x_n,\lfloor x_n\rfloor,\lfloor x_n^3\rfloor,\ldots,\lfloor x_n^{3^{L-1}}\rfloor)\ne 0,
 \qquad x_n=A^{3^{n+1}},
$$
for all sufficiently large $n$. Equivalently, these sequences are algebraically independent over $\mathbb Q$ after restriction to any infinite subsequence (`window_independent`). The transfers to the two estimates for sums remain open in Lean.

## Lean statements

The namespace is `ReciprocalFloorSeries`. The index `n` represents $j=n+1$. The exponent is the supremum of the nonnegative real exponents permitted by mathlib's `LiouvilleWith`, with values in the extended nonnegative reals. Allowing a constant in the error bound preserves the supremum.

| File | Main declarations |
|---|---|
| [Lower](ReciprocalFloorSeries/Lower.lean) | `growth_le_exponent`, `irrational_series`, `exponent_top`, `two_le_growth` |
| [Subsequence](ReciprocalFloorSeries/Subsequence.lean) | `growth_eq_subsequence`, `subsequence_lower` |
| [IntegerBase](ReciprocalFloorSeries/IntegerBase.lean) | `integer_base_lower`, `growth_ones`, `integer_base_strict` |
| [Window](ReciprocalFloorSeries/Window.lean) | `Window.next_digit`, `Window.eventual_mass` |
| [Upper](ReciprocalFloorSeries/Upper.lean) | `Window.Separation`, `exponent_eq_of_separation` |
| [Family](ReciprocalFloorSeries/Family.lean) | `Family.PrefixEstimate`, `Family.independent_of_translates` |
| [Stability](ReciprocalFloorSeries/Stability.lean) | `Family.independent_of_stable`, `Family.independent_of_prefix` |
| [Sparse](ReciprocalFloorSeries/Sparse.lean) | `Family.stable_of_sparse`, `Family.independent_sparse` |

## Reproduction

Use Git and elan. The toolchain selects Lean 4.35.0 and the manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Cases.lean
lake env lean checks/Verify.lean
```

The [audit](checks/Verify.lean) checks 36 declarations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. A local con-ron replay accepted 28,930 declarations including dependencies.

### Adelic target

Run these commands from the repository root. This independent Lake package uses Lean 4.35.0-rc3, [mathlib 5e0c4e5](https://github.com/leanprover-community/mathlib4/tree/5e0c4e5239cb0a2d86d68a884bf52cfd963fce22) and Ralf Stephan's [Subspace-Theorems e345643](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). The window results apply the fixed-scale separation theorem from [rational-power-floor-rigidity dc455ed](https://github.com/ixixi/rational-power-floor-rigidity/tree/dc455edfdf027db83e2fe60c5f2a61020a32ee6a). Keeping it separate preserves the root library's toolchain for downstream users.

```bash
cd adelic
lake resolve-deps
lake exe cache get
lake build
lake env lean Verify.lean
```

The four declarations in [this audit](adelic/Verify.lean) use the same three axioms. A local con-ron replay accepted 83,446 declarations including dependencies.

OpenAI Codex developed the Lean proofs.
