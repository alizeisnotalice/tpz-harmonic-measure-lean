# TPZ v1.0 proof blueprint

This is a reading guide to the **public Lean development**. The arrows below summarize the proof route, not the complete Lean import graph. For the exact public statements and the independent transcription checked by Lean, start with the [theorem map](THEOREMS.md).

In every dimension considered here, the objects are connected open subsets of Euclidean space with an interior pole and nonzero finite-exit Brownian harmonic measure. The dimension of the measure is the infimum over Borel sets carrying its full mass.

## Proof at a glance

```mermaid
flowchart TD
    Exit["Brownian finite-exit measure and carrier dimension"] --> G["Geometric transfer for connected domains"]
    F["Gaussian Fisher / fixed-source estimate"] --> T11["Theorem 1.1: dimension-dependent deficit"]
    G --> T11
    A["Exact Bernstein certificate"] --> E["Torus heat-entropy duality"]
    E --> S["Euclidean fixed-source spectral estimate"]
    N["Torus-to-Newton Hessian comparison"] --> S
    S --> T12["Theorem 1.2: three-dimensional deficit 41/81"]
    G --> T12
    T11 --> C13["Corollary 1.3: strict Bishop bound"]
    T12 --> C13
```

## Where to read

1. **Model and geometric transfer.** [Brownian exit measures](../formalization/Harmonic/PathExit.lean) and [the paper definitions](../formalization/Codimension/PaperStatements.lean) fix the objects used in the final statements. [ClockGeometricImplication](../formalization/Codimension/ClockGeometricImplication.lean) proves the transfer for connected domains (`geometricImplication_proved`).
2. **All-dimensional route.** [FisherFixedSourceProof](../formalization/Codimension/FisherFixedSourceProof.lean) proves the fixed-source estimate (`fisherFixedSourceBound_proved`) and combines it with the geometric transfer to obtain Theorem 1.1.
3. **Three-dimensional route.** The [Bernstein certificate](../formalization/Codimension/BernsteinReplay.lean) underpins the [heat-entropy inequality on the unit torus](../formalization/Codimension/TorusEntropyDuality.lean). The [Frostman source comparison](../formalization/Codimension/TorusFrostmanComparison.lean) connects the periodic and Euclidean Hessians. [SpectralFixedSourceProof](../formalization/Codimension/SpectralFixedSourceProof.lean) closes the fixed-source estimate, which [MainResults](../formalization/Codimension/MainResults.lean) combines with the geometric transfer to prove Theorem 1.2.
4. **Strict ICM bound.** In [MainResults](../formalization/Codimension/MainResults.lean), Corollary 1.3 combines the three-dimensional estimate with Theorem 1.1 in dimensions four and higher. It gives an upper bound on the dimension of the measure, not an exact value or a bound on the dimension of the entire boundary.

## Check the proof, not just this guide

The [main audit](../formalization/scripts/AuditMain.lean) connects each Lean theorem to an independent transcription of its manuscript statement. The [reproduction instructions](../formalization/README.md) explain how to rebuild, audit transitive axioms, rerun the rational certificate, and compare regenerated Lean proof source.
