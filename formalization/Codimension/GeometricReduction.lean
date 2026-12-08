module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Linarith

public section

/-!
# The limiting step in the nested Green-domain comparison

Section 2 of Tang--Peng--Zheng, *Heat Entropy, Green Curvature, and the
Codimension of Harmonic Measure* (v1.0, 2026-12-07), constructs repaired
domains with endpoint masses `m j = μ_j(F)` converging to a strictly positive
limit.  Proposition 2.4 supplies a successive-stage estimate

`(β - 1) * m j ≤ C * m (j + 1)`.

The lemma below is the formal, order-theoretic final passage used in the proof
of Theorem 2.1.  It deliberately separates this passage from the unformalized
potential-theoretic construction of the repaired domains and the Green
comparison that provides the hypothesis.
-/

open Filter Topology

namespace Codimension

/-- A uniform estimate between successive terms of a real sequence with a
strictly positive limit passes to the same estimate between its coefficients.

In the paper this is applied to `m j = μ_j(F)`, `a = β - 1`, and to the
fixed-source comparison constant `c`. -/
theorem coefficient_le_of_successive_mass_bound
    {m : ℕ → ℝ} {a c L : ℝ}
    (hm : Tendsto m atTop (𝓝 L)) (hL : 0 < L)
    (hbound : ∀ᶠ j in atTop, a * m j ≤ c * m (j + 1)) :
    a ≤ c := by
  have hshift : Tendsto (fun j : ℕ ↦ m (j + 1)) atTop (𝓝 L) := by
    simpa [Function.comp_def, add_comm] using hm.comp (tendsto_add_atTop_nat 1)
  have hleft : Tendsto (fun j : ℕ ↦ a * m j) atTop (𝓝 (a * L)) :=
    tendsto_const_nhds.mul hm
  have hright : Tendsto (fun j : ℕ ↦ c * m (j + 1)) atTop (𝓝 (c * L)) :=
    tendsto_const_nhds.mul hshift
  have hlimit : a * L ≤ c * L :=
    le_of_tendsto_of_tendsto hleft hright hbound
  nlinarith

/-- The numerical specialization of the previous lemma used after writing
`β - 1 = 1 - δ` in the fixed-source geometric implication. -/
theorem one_sub_delta_le_of_successive_mass_bound
    {m : ℕ → ℝ} {δ c L : ℝ}
    (hm : Tendsto m atTop (𝓝 L)) (hL : 0 < L)
    (hbound : ∀ᶠ j in atTop, (1 - δ) * m j ≤ c * m (j + 1)) :
    1 - δ ≤ c :=
  coefficient_le_of_successive_mass_bound hm hL hbound

end Codimension
