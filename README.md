# Local gradient exponents for deep matrix factorization

Given an exact factorization of a nonzero singular real square matrix, how small can the gradient of the squared Frobenius loss be near those particular factors?

The manuscript gives the exact exponent for three factors in terms of six ranks. At every depth it characterizes the square-root inequality by additivity of the factor nullities. An excess of one gives exponent 3/4. For a corank-one target with *m* singular factors the exponent is 1 − 1/(2*m*). Section 5 gives a path lower bound and identifies the remaining higher-depth conjecture.

[Manuscript (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Bibliography](paper/paper.bib)

The paper builds with <code>latexmk -pdf paper.tex</code> from the <code>paper</code> directory. The project uses Lean 4.35.0 and mathlib v4.35.0 for its formal development.

## Lean verification

The Lean solution derives the gradient with respect to any entry of any factor. On a two-dimensional matrix family with any prescribed set of joins, it computes the squared loss and the full gradient exactly and excludes every smaller exponent in the ambient matrix space. It also proves the Frobenius rank inequality, the nullity accounting identities, the scalar path inequality, the robust outer-product graph estimate, and the one-factor square-root bound.

The interval decomposition, the transfer from a transverse subspace to the full matrix space, and the general pointwise classification still require formal proofs. The manuscript contains their mathematical proofs. Each machine-checked target is listed in the [Palomar metadata](formalization.yaml).

Run <code>lake build</code> followed by <code>lake env lean -DwarningAsError=true scripts/Audit.lean</code>. The CI workflow additionally checks the standalone challenge and replays the solution with the sandboxed Comparator.
