# Local gradient exponents for deep matrix factorization

Given an exact factorization of a nonzero singular real square matrix, how small can the gradient of the squared Frobenius loss be near those particular factors?

The manuscript gives the exact exponent for three factors in terms of six ranks. At every depth it characterizes the square-root inequality by additivity of the factor nullities. An excess of one gives exponent 3/4. For a corank-one target with *m* singular factors the exponent is 1 − 1/(2*m*). Section 5 gives a path lower bound and identifies the remaining higher-depth conjecture.

[Manuscript (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Bibliography](paper/paper.bib)

The paper builds with <code>latexmk -pdf paper.tex</code> from the <code>paper</code> directory. The project uses Lean 4.35.0 and mathlib v4.35.0 for its formal development.
