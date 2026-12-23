# Reciprocal floor series

This Lean 4 library proves a lower bound for the irrationality exponent of a signed series. Let $A>1$ be real. For a sequence of rational numbers $(a_j)_{j\ge 1}$ taking only finitely many values, write $j_1<j_2<\cdots$ for the indices of its nonzero terms. Assume there are infinitely many such indices. Then

$$
x=\sum_{j\ge 1}\frac{a_j}{\lfloor A^{3^j}\rfloor}
\qquad\text{is irrational, and}\qquad
\mu(x)\ \ge\ \limsup_{\ell\to\infty}
\frac{3^{j_{\ell+1}}}{\sum_{k=1}^{\ell}3^{j_k}}\ \ge\ 2.
$$

In particular, an infinite limsup gives a Liouville number. The proof uses the product of the denominators as a common denominator after clearing the coefficients. Reduction of the fraction can only help. Eventually the first omitted nonzero term dominates the remaining tail, even with signed coefficients.

For **integer** $A>1$, the last denominator clears the entire partial sum. We prove $\mu(x)\ge3$ in this case. With every coefficient equal to one the displayed limsup is two, so equality fails. The upper bound for nonintegral rational bases and algebraic independence of families of such sums are separate questions.

## Lean statements

The namespace is `ReciprocalFloorSeries`. The index `n` represents $j=n+1$. The exponent is the supremum of the nonnegative real exponents permitted by mathlib's `LiouvilleWith`, with values in the extended nonnegative reals. Allowing a constant in the error bound preserves the supremum.

| File | Main declarations |
|---|---|
| [Lower](ReciprocalFloorSeries/Lower.lean) | `growth_le_exponent`, `irrational_series`, `exponent_top`, `two_le_growth` |
| [Subsequence](ReciprocalFloorSeries/Subsequence.lean) | `growth_eq_subsequence`, `subsequence_lower` |
| [IntegerBase](ReciprocalFloorSeries/IntegerBase.lean) | `integer_base_lower`, `growth_ones`, `integer_base_strict` |

## Reproduction

Use Git and elan. The toolchain selects Lean 4.35.0 and the manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Cases.lean
lake env lean checks/Verify.lean
```

The [audit](checks/Verify.lean) checks 14 declarations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. A local con-ron replay accepted 18,083 declarations including dependencies. OpenAI Codex developed the Lean proofs.
