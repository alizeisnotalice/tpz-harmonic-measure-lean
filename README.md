# Heat Entropy, Green Curvature, and the Codimension of Harmonic Measure

**Yibo Peng · Haotian Tang · Zhihao Zheng** (alphabetical by family name)

| Author | Affiliation |
| --- | --- |
| Yibo Peng | School of Mathematical Sciences, Beijing Normal University, Beijing, China |
| Haotian Tang | School of Mathematical Sciences, Beijing Normal University, Beijing, China |
| Zhihao Zheng | School of Physics and Astronomy, Beijing Normal University, Beijing, China |

Lean 4 formalization accompanying the TPZ v1.0 manuscript (December 7, 2026). This repository contains the formal proofs of Theorems 1.1 and 1.2 and Corollary 1.3, their exact certificate, and reproduction instructions.

## Start here

- [Proof blueprint](blueprint/README.md): the mathematical route and its main dependencies.
- [Theorem map](blueprint/THEOREMS.md): exact manuscript-to-Lean correspondence.
- [Formalization metadata](formalization.yaml) and [citation](CITATION.cff).
- [Lean source and full replay instructions](formalization/README.md).

## Main results

For connected open domains and interior poles with nonzero finite-exit Brownian harmonic measure in dimension $n$, let $d_n$ denote the supremum of its upper Hausdorff dimension and set $b_n=n-d_n$.

| Manuscript result | Formal conclusion |
| --- | --- |
| Theorem 1.1 | For every $n\ge3$, $b_n\ge\delta_n>(3-\sqrt5)/2$, where $\delta_n=\bigl(3n+1-\sqrt{(n-1)(5n-1)}\bigr)/(2(n+3))$. |
| Theorem 1.2 | $b_3\ge41/81$, equivalently $d_3\le202/81<5/2$. |
| Corollary 1.3 | $d_n<n-1/(n-1)$ for every $n\ge3$, strengthening the upper bound proposed in [Bishop's ICM survey](https://www.math.stonybrook.edu/~bishop/papers/icm_proof.pdf#page=14). |

These are universal upper bounds on the dimension of the measure, not on the dimension of the whole boundary. They do not identify the exact extremal dimensions or an extremizing domain.

## Reproduce

Install elan (with Lake), Git, and Python 3. The Lean toolchain and Mathlib revision are pinned.

```sh
cd formalization
lake exe cache get   # Optional: download the pinned Mathlib build cache.
./scripts/replay.sh --require-main
```

The script builds the source, checks the three theorem statements and their transitive axioms, reruns the rational certificate, and compares regenerated Lean code. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted by the audit. The main results were rebuilt from clean project directories in two separate environments. This is not a claim of journal peer review.

- [Main declarations](formalization/Codimension/MainResults.lean)
- [Formal statements and definitions](formalization/Codimension/PaperStatements.lean)
- [Reproduction details](formalization/README.md)
- [Citation metadata](CITATION.cff)

## 研究成果（中文）

彭奕博、唐浩天（北京师范大学数学科学学院），郑之浩（北京师范大学物理与天文学院），按姓氏拼音排列。该仓库公开三条 Lean 4 主定理及复现步骤：三维调和测度的维数上界为 202/81；所有 n ≥ 3 的维数亏量统一大于约 0.382，因而严格加强 Bishop 的 ICM 上界。这些结果没有确定最优常数。
