# Heat Entropy, Green Curvature, and the Codimension of Harmonic Measure

Lean 4 proofs for Theorems 1.1 and 1.2 and Corollary 1.3 of TPZ v1.0, by Yibo Peng, Haotian Tang, and Zhihao Zheng (listed alphabetically by family name). See the [repository overview](../README.md) for scope, attribution, and citation.

## Reproduce the main results

You need elan/Lake, Git, a POSIX shell and Python 3. Lean is pinned to
**4.36.0** and Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Lake lockfile pins
the transitive package revisions. No project build artifacts or package
caches are included. From this directory:

```sh
lean --version
lake exe cache get
./scripts/replay.sh --require-main
```

The first access downloads the pinned toolchain and dependencies. The
Mathlib cache is optional; if its service is unavailable, use
`./scripts/replay.sh --require-main` to build from source instead, which
takes substantially longer. No credentials, private repositories, or
local editor skills are required.

The **full-paper gate** compiles the package, checks each exact statement
from `scripts/AuditMain.lean`, audits its transitive axiom dependencies,
runs a separate Python rational certificate check, and compares
regenerated Lean code with the checked-in Bernstein certificate. The
only permitted Lean axioms are `Classical.choice`, `Quot.sound`,
and `propext`. To additionally check the individual intermediate
declarations listed in `Audit.lean`, run `./scripts/replay.sh` without
the flag.

## Exactly what is checked

| Manuscript | Lean result | Independent statement |
| --- | --- | --- |
| Theorem 1.1 | `Codimension.theorem11` | `Codimension.Paper.expected11` |
| Theorem 1.2 | `Codimension.theorem12` | `Codimension.Paper.expected12` |
| Corollary 1.3 | `Codimension.corollary13` | `Codimension.Paper.expected13` |

Theorem 1.1 checks the given dimension-dependent deficit and its strict
golden-ratio bound for every integer dimension at least three.
Theorem 1.2 checks (b_3 \ge 41/81) and (d_3 \le 202/81).
Corollary 1.3 checks the Borel-carrier conclusion for connected open
sets with nonzero finite-exit harmonic measure and the strict
(1/(n-1)) comparisons in all dimensions at least three. These are bounds,
not equalities for the exact extremal constants.

The three results in `Codimension/MainResults.lean` take no unproved
analytic or geometric premise. The mathematical scope is stated in
`Codimension/PaperStatements.lean`: exit measure is the Brownian
finite-exit measure; Hausdorff dimension is taken over Borel carriers;
the supremum ranges over connected open sets and poles with nonzero
exit measure. This package is a Lean verification of those
formalizations, not a claim of external peer review.

### Finding the main proof steps

- `ClockGeometricImplication.lean`: the geometric transfer from
  Newton–Hessian bounds to conclusions for arbitrary connected domains.
- `FisherFixedSourceProof.lean`: the all-dimensional Fisher bound
  and the proof of Theorem 1.1.
- `TorusEntropyDuality.lean`: the bounded positive-density form of the
  unit-torus entropy-duality inequality (Lemma 4.3).
- `SpectralLocalFixedSource.lean`: the original Euclidean directional
  curvature, bounded using the genuine periodic Green convolution and
  trace-free matrix pairing.
- `SpectralFixedSourceProof.lean`: mass normalization, dilation and
  the two limits closing Theorem 4.1 with coefficient (40\delta/41).
- `BernsteinReplay.lean` and the two Python scripts in `scripts/`:
  independent rational replay on the 13-by-7 grid and 14 dyadic
  rectangles (maximum subdivision depth 8), followed by generated
  Lean-source comparison.
