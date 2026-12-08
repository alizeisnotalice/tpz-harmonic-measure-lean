module

public import Codimension.DeBruijnPointwise
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set
open scoped Laplacian Topology

namespace Codimension


/-- The exact dominated-differentiation bridge for finite-source Gaussian entropy.
The hypotheses isolate only the spatial, integrable time-window majorant; the pointwise
derivative is supplied by the proved Gaussian heat PDE and logarithmic chain rule. -/
theorem hasDerivAt_gaussianEntropyIntegral_of_dominated {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v : ℝ} (hv : 0 < v)
    (hmeas : ∀ᶠ t in 𝓝 v, AEStronglyMeasurable
      (fun x : Ambient n => gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x)))
    (hint : Integrable (fun x : Ambient n =>
      gaussianConvolution μ v x * Real.log (gaussianConvolution μ v x)))
    (hderiv_meas : AEStronglyMeasurable (fun x : Ambient n =>
      ((Δ (gaussianConvolution μ v)) x / 2) * (Real.log (gaussianConvolution μ v x) + 1)))
    {bound : Ambient n → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ᵐ x : Ambient n ∂volume, ∀ t ∈ Ioo (v / 2) (2 * v),
      |((Δ (gaussianConvolution μ t)) x / 2) *
        (Real.log (gaussianConvolution μ t x) + 1)| ≤ bound x) :
    Integrable (fun x : Ambient n =>
      ((Δ (gaussianConvolution μ v)) x / 2) * (Real.log (gaussianConvolution μ v x) + 1)) ∧
      HasDerivAt (fun t => ∫ x : Ambient n,
        gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x))
      (∫ x : Ambient n, ((Δ (gaussianConvolution μ v)) x / 2) *
        (Real.log (gaussianConvolution μ v x) + 1)) v := by
  have hs : Ioo (v / 2) (2 * v) ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (v / 2) (2 * v)) hs
    hmeas hint hderiv_meas hbound hbound_int
  filter_upwards with x
  intro t ht
  exact hasDerivAt_gaussianConvolution_mul_log μ hμ (by linarith [ht.1]) x

end Codimension
