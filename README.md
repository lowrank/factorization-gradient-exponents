# Local gradient exponents for deep matrix factorization

Given an exact factorization of a nonzero singular real square matrix, how small can the gradient of the squared Frobenius loss be near those particular factors?

The manuscript gives a finite rank test at every depth. If *K* is the largest feasible number of breaks in equation (3), the sharp exponent is 1 − 1/(2*K*). The test uses the ranks of all consecutive products at the prescribed factors. The proof realizes a lower-bound path in a nearby exact factorization and obtains the upper bound by weighted rescaling and induction on the rank strata.

For three factors, six ranks determine which of 1/2, 3/4 and 5/6 occurs. At every depth additivity of the factor nullities characterizes 1/2, and an excess of one gives 3/4. If one factor has the same rank as the target, the exponent is 1 − 1/(2*m*), where *m* counts all singular factors. This includes every target of corank one.

[Manuscript (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Bibliography](paper/paper.bib)

The paper builds with <code>latexmk -pdf paper.tex</code> from the <code>paper</code> directory. The project uses Lean 4.35.0 and mathlib v4.35.0 for its formal development.

## Computing the exponent

Given the consecutive-product nullities as natural numbers, `feasibleMaximum` evaluates the finite test exactly. For the four coordinate projections in Section 5, each subproduct kills the distinct coordinates in the corresponding segment of `1, 2, 2, 3`. The following returns `2`, giving exponent 3/4.

```lean
import Solution
open FactorizationExponents

#eval feasibleMaximum 4 4 1 (fun a b =>
  ((([1, 2, 2, 3] : List Nat).take b).drop a).eraseDups.length)
```

`matrix_maximum_spec` proves that the computation gives the positive largest feasible size for the rank table of every singular matrix product.

## Lean verification

The Lean solution derives the gradient with respect to any entry of any factor. On a two-dimensional matrix family with any prescribed set of joins, it computes the squared loss and the full gradient exactly and excludes every smaller exponent in the ambient matrix space. The two-parameter cubic example is verified in the ambient space, as is the sharp square-root result at any depth when all factors except possibly one are invertible. Additional theorems prove the Frobenius rank inequality, nullity accounting, the scalar path inequality, and the robust outer-product graph estimate.

Lean also checks that a path through overlapping intervals gives an actual feasible set of breaks. It differentiates the weighted scaling law, proves the Euler and adjoint identities, and shows that the upper bound on the whole punctured ball follows from local estimates at just the zeros on a sphere. The three-factor rank test and the count of singular factors when one factor has target rank are verified for actual matrices.

The full classification is stated in Lean as `PointwiseRankFormula`. Its end-to-end proof still requires the interval decomposition, the rank-stratum closure theorem, the transverse coordinates and the comparison with the full matrix gradient. The manuscript proves the classification using the published closure theorem. Each machine-checked target is listed in the [Palomar metadata](formalization.yaml).

Run <code>lake build</code> followed by <code>lake env lean -DwarningAsError=true scripts/Audit.lean</code>. The CI workflow additionally checks the standalone challenge and replays the solution with the sandboxed Comparator.
