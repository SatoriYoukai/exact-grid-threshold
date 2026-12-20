# The exact grid threshold for embeddings into $\ell_p$

Siyuan Li

The [paper](main.pdf) and its [source](main.tex) answer
[Eskenazis, Mendel and Naor, Question 12](https://arxiv.org/pdf/1808.02179v2#page=8).

For a finite metric space $X$, let $p_\alpha(X)$ be the infimum of the real
$p\ge2$ for which $X$ embeds into real $\ell_p$ with distortion strictly
less than $\alpha$. Give $G_{m,n}=\{0,\dots,m-1\}^n$ the maximum metric.

For every integer $\alpha\ge2$ and all positive integers $m,n$, the
threshold is **$\alpha+2$ points per axis**, or **diameter $\alpha+1$**.

- When $m\le\alpha+1$, we have $p_\alpha(G_{m,n})=2$.
- When $m\ge\alpha+2$, we have

$$
\max\left\{2,\frac{\log n}{25\log\alpha}\right\}
\le p_\alpha(G_{m,n})
\le\max\left\{2,\frac{\log n}{\log\alpha}\right\}.
$$

At every fixed positive diameter $D$, the optimal distortion of
$G_{D+1,n}$ in $\ell_p$ tends to $D$ whenever $2\le p=o(\log n)$.

## Proof

A shared coordinate for each unit edge shortens the image of each
unit pair in a Euclidean simplex construction. This gives strict
distortion below $\alpha$ even at diameter $\alpha$.

In the opposite direction, choose a random axis. On every other axis
choose two endpoints independently from the same random unit interval.
On the selected axis compare choosing two equal endpoints of the whole
grid with choosing the two opposite endpoints. The resulting laws
have the same marginals. Orthogonality of the random signs bounds
the difference of the two probabilities on each rectangle.

Round each scalar coordinate of an embedding to a geometric sequence.
For pairs of very different magnitude, replace the distance raised
to the power $p$ by the sum of the individual $p$th powers. These
terms cancel between the two laws. Only a bounded number of comparable
scales per rounded value require the rectangle estimate.

## Verification

The [Lean project](lean/README.md) formalizes the exact transition with a
positive lower-bound constant depending on the integer $\alpha$. The
[main theorems](lean/GridJump/Threshold.lean) are `GridJump.grid_jump`,
`GridJump.threshold_iff` and `GridJump.diameter_threshold_iff`. The
[distortion identities](lean/GridJump/Distortion.lean) identify the two
infima with the usual Lipschitz formulation. The paper
also gives the explicit factor $1/25$ and the fixed-diameter limit. These
sharper quantitative statements are proved in the paper only.

The machine proof uses coordinates indexed by ordered pairs for the
small-grid construction. The paper uses coordinates indexed by vertices
and unit edges. Both constructions give a strict improvement at the
critical diameter.

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and hyperref,
Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build GridJump
lake env lean Audit.lean
~~~

The supplied PDF was built with pdfLaTeX. A regenerated PDF may have
different metadata.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed the proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
