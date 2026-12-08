# Manuscript-to-Lean correspondence

| TPZ v1.0 | Lean theorem in [MainResults.lean](../formalization/Codimension/MainResults.lean) | Independent target in [PaperStatements.lean](../formalization/Codimension/PaperStatements.lean) | Scope |
| --- | --- | --- | --- |
| Theorem 1.1 | `Codimension.theorem11` | `Codimension.Paper.expected11` | Explicit positive uniform floor for the dimension deficit, with a dimension-dependent bound, for every integer dimension at least three. |
| Theorem 1.2 | `Codimension.theorem12` | `Codimension.Paper.expected12` | Universal three-dimensional bound: the deficit is at least 41/81 and the extremal measure dimension is at most 202/81. |
| Corollary 1.3 | `Codimension.corollary13` | `Codimension.Paper.expected13` | Strict Bishop comparison and the corresponding Borel full-mass carrier statement for every dimension at least three. |

The [main audit](../formalization/scripts/AuditMain.lean) checks these correspondences using explicit equivalences and audits each theorem's transitive axioms. This list does not claim that the bounds are sharp or that the work has undergone journal peer review.
