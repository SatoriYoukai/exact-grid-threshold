# The exact grid threshold in Lean

This standalone project proves the phase transition in Eskenazis, Mendel and Naor, Question 12. For each integer α ≥ 2, the first grid requiring a logarithmic exponent has α + 2 points per axis, or diameter α + 1.

## Rebuild and inspect

Use Lean 4.33.1 via the included `lean-toolchain` file. The project pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and records transitive dependencies in `lake-manifest.json`. From this directory on a machine with Elan and Git, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build GridJump
lake env lean Audit.lean
sha256sum -c SHA256SUMS
```

The cache command retrieves precompiled mathlib dependencies and can be omitted when they are already present. `Audit.lean` displays theorem types and checks the axiom dependencies of the main claims and intermediate results. The expected axiom set is contained in `propext`, `Classical.choice`, and `Quot.sound`.

## Results

All names below belong to the namespace `GridJump`.

* [Threshold.lean](GridJump/Threshold.lean) proves `grid_jump`. For each fixed α there is b > 0 such that for every positive dimension n and every positive m, the exponent equals 2 when m ≤ α + 1. For m ≥ α + 2 it lies between max(2, b log n) and max(2, log n / log α).
* `threshold_iff` allows an arbitrary positive starting dimension and proves that the only threshold in the point-count convention is α + 2. The corresponding `diameter_threshold_iff` uses m = d + 1. The theorem `suggested_threshold_fails` excludes the proposed α in both conventions.
* The lower bound gives the positive constant requested in Question 12. The explicit numerical lower-bound coefficient in the paper and the separate asymptotic result for fixed diameter are outside the formalized claims.

## Definitions and infima

[Basic.lean](GridJump/Basic.lean) uses `Grid m n = Fin n → Fin m`, obtained from the one-based grid by translation. The distance `gd` takes the maximum of the coordinatewise absolute differences. [Geometry.lean](GridJump/Geometry.lean) supplies the coordinate bounds, attainment and the inclusion of a smaller grid.

For real p ≥ 2, `SeqLp p` consists of real sequences whose absolute p-th powers have a summable series. The function `cost` sums the absolute p-th powers of coordinate differences. [Lift.lean](GridJump/Lift.lean) proves `summable_cost` via mathlib's closure of `Memℓp` under subtraction. Hence `seqDist` in [Distortion.lean](GridJump/Distortion.lean) is precisely the real sequence-space distance.

For an injection f, `forwardLip` and `inverseLip` are the suprema of the direct and reciprocal distance ratios over distinct grid points. The latter pairs index exactly the distinct pairs of the image. With no distinct pair, `distortion` assigns the value 1. In the nontrivial case take t to be the reciprocal of the inverse Lipschitz constant and s = t^p. The two inequalities in `Realizes` then hold at c equal to the product of the suprema. Conversely s > 0 gives the positive scale t = s^(1/p), forward Lipschitz constant at most tc, and inverse Lipschitz constant at most 1/t. A zero scale is excluded and coincident points give zero on both sides. In the singleton case any positive scale works at c = 1. Theorems `cp_eq_sInf_distortion` and `pAlpha_eq_sInf_distortion` prove the two infimum identities with the strict inequality intact.

[Finite.lean](GridJump/Finite.lean) embeds finite coordinates into sequences by zero extension. [Canonical.lean](GridJump/Canonical.lean) uses the coordinate inclusion to prove both sets of candidates nonempty. For fixed p ≥ 2 one can take c = n, and for some sufficiently large p one can take c = 3/2. The lower bounds on the two sets are 1 and 2 respectively. [Upper.lean](GridJump/Upper.lean) considers every exponent strictly above the claimed upper bound. Neither infimum is assumed to be attained.

## Proof outline

* [SmallCore.lean](GridJump/SmallCore.lean) and [Small.lean](GridJump/Small.lean) use an alternative two-distance realization. For N vertices, the ordered pair (i,j) contributes the coordinate 1[i = x] + t(i,j) 1[j = x] to vertex x, with t equal to 1 at distance at most one and −1 otherwise. For distinct vertices the squared distances are 4N and 4N + 8. This yields a strict witness even when the grid diameter equals α.
* [Experiment.lean](GridJump/Experiment.lean) and [TrialDist.lean](GridJump/TrialDist.lean) construct the two finite uniform experiments on the subgrid of diameter D = α + 1. [Bessel.lean](GridJump/Bessel.lean) bounds sums of squared differences by telescoping along a coordinate and using orthogonality on a binary cube. [Mix.lean](GridJump/Mix.lean) and [MixEnd.lean](GridJump/MixEnd.lean) obtain matching endpoint averages and a bilinear estimate with factor D²/n.
* [Geometric.lean](GridJump/Geometric.lean) constructs signed geometric bins. [Bill.lean](GridJump/Bill.lean) compares the discretized cost with the original p-th powers. [Coeff.lean](GridJump/Coeff.lean) and [Residual.lean](GridJump/Residual.lean) control the part left after subtracting the common marginal terms. [Scalar.lean](GridJump/Scalar.lean) chooses the discretization before quantifying over real p ≥ 2.
* [Lift.lean](GridJump/Lift.lean) centers each sequence at a fixed image point and sums the scalar estimates. [Large.lean](GridJump/Large.lean) restricts to the subgrid and uses the strict infimum inequality to find a witness. [LogBound.lean](GridJump/LogBound.lean) extracts a logarithmic lower bound uniform in p.
